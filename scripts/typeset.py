#!/usr/bin/env python3
"""Generate the standalone XeLaTeX sources from the two repository manuscripts."""
# SPDX-License-Identifier: MIT
import argparse
import os
import re
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.parse import urljoin

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PAPER_URL = "https://github.com/LVfa/anderson-strict-rate/blob/main/paper/"

ESC = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "#": r"\#",
       "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}"}

def plain(text):
    return "".join(ESC.get(c, c) for c in text)


TOKEN = re.compile(r"(\$[^\n$]+\$|" + chr(96) + r"[^" + chr(96) + r"]+" + chr(96)
                   + r"|\[[^\]\n]+\]\([^\s)]+\)|\*\*[^*]+\*\*|\*[^*]+\*)")

def code(text):
    if re.fullmatch(r"[a-f0-9]{40}", text):
        chunks = [text[i:i+8] for i in range(0, len(text), 8)]
    else:
        chunks = re.split(r"(?<=[._/-])|(?<=[a-z0-9])(?=[A-Z])", text)
    return r"\texttt{" + r"\allowbreak{}".join(plain(s) for s in chunks) + "}"


def inline(text):
    parts = []
    for token in TOKEN.split(text):
        if token.startswith("$") and token.endswith("$"):
            parts.append(token)
        elif token.startswith(chr(96)) and token.endswith(chr(96)):
            parts.append(code(token[1:-1]))
        elif token.startswith("[") and "](" in token and token.endswith(")"):
            label, url = token[1:-1].split("](", 1)
            if url.startswith("https://"):
                link_text = plain(label)
            else:
                url = urljoin(PAPER_URL, url)
                link_text = code(label)
            parts.append(r"\href{" + url + "}{" + link_text + "}")
        elif token.startswith("**") and token.endswith("**"):
            parts.append(r"\textbf{" + inline(token[2:-2]) + "}")
        elif token.startswith("*") and token.endswith("*"):
            parts.append(r"\emph{" + plain(token[1:-1]) + "}")
        else:
            parts.append(plain(token))
    return "".join(parts)


PREAMBLE = r"""% SPDX-License-Identifier: CC-BY-4.0
% Copyright 2026 LVfa. Derived from the corresponding Markdown manuscript.
\documentclass[11pt,a4paper]{article}
\usepackage[margin=25mm,top=22mm,bottom=24mm]{geometry}
\usepackage{amsmath,fontspec,unicode-math}
\setmainfont[BoldFont=lmroman10-bold.otf,ItalicFont=lmroman10-italic.otf,
  BoldItalicFont=lmroman10-bolditalic.otf]{lmroman10-regular.otf}
\setmonofont{lmmono10-regular.otf}
\setmathfont{latinmodern-math.otf}
\usepackage[unicode,hidelinks]{hyperref}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.47em plus 0.1em minus 0.05em}
\setlength{\emergencystretch}{2em}
\widowpenalty=7000
\clubpenalty=7000
\raggedbottom
"""

def make_tex(language):
    blocks = (PAPER / (language + ".md")).read_text(encoding="utf-8").strip().split("\n\n")
    title, byline, date = (s.strip() for s in blocks[:3])
    title = title.removeprefix("# ")
    author = byline.strip("*")
    preamble = PREAMBLE
    if language == "zh-Hans":
        preamble += r"""
\usepackage{xeCJK}
\setCJKmainfont[BoldFont=FandolSong-Bold.otf]{FandolSong-Regular.otf}
\setCJKmonofont{FandolFang-Regular.otf}
"""
    preamble += (r"\hypersetup{pdftitle={" + title + "},pdfauthor={" + author + "},pdflang={" + language + "}}\n"
                 + r"\title{\Large\bfseries " + title + "}\n"
                 + r"\author{" + author + "}\n" + r"\date{" + date + "}\n")
    out = [preamble, r"\begin{document}", r"\maketitle"]
    for block in blocks[3:]:
        block = block.strip()
        if not block:
            continue
        if block.startswith("$$\n") and block.endswith("\n$$"):
            out.append("\\[\n" + block[3:-3] + "\n\\]")
        elif block.startswith("## "):
            out.append(r"\section*{" + inline(block[3:]) + "}")
        elif block.startswith("- "):
            out.append("\\begin{itemize}\n"
                       + "\n".join(r"\item " + inline(line[2:]) for line in block.splitlines())
                       + "\n\\end{itemize}")
        elif re.match(r"^1\. ", block):
            refs = [re.sub(r"^\d+\. ", "", line) for line in block.splitlines()]
            out.append("\\begin{enumerate}\n"
                       + "\n".join(r"\item " + inline(s) for s in refs)
                       + "\n\\end{enumerate}")
        else:
            out.append(inline(block))
    out.append(r"\end{document}")
    return "\n\n".join(out) + "\n"


def embed_gb1(cmap_path, pdf_path):
    """Supply explicit Unicode mappings for the embedded Adobe-GB1 fonts."""
    from pypdf import PdfReader, PdfWriter
    from pypdf.generic import DecodedStreamObject, NameObject

    data = cmap_path.read_bytes()
    if b"/CMapName /Adobe-GB1-UCS2 def" not in data:
        raise ValueError("Expected Adobe's Adobe-GB1-UCS2 CMap")
    reader = PdfReader(pdf_path)
    writer = PdfWriter(clone_from=reader)
    fonts = {}
    for page in writer.pages:
        for ref in page["/Resources"]["/Font"].values():
            font = ref.get_object()
            descendants = font.get("/DescendantFonts")
            if not descendants:
                continue
            info = descendants[0].get_object()["/CIDSystemInfo"]
            if (info["/Registry"], info["/Ordering"]) == ("Adobe", "GB1"):
                if font["/Encoding"] != "/Identity-H":
                    raise ValueError("Expected direct horizontal CID encoding")
                fonts[ref.idnum] = font
    if not fonts:
        raise ValueError("No Adobe-GB1 fonts in PDF")
    missing = [font for font in fonts.values() if "/ToUnicode" not in font]
    if not missing:
        return
    stream = DecodedStreamObject()
    stream.set_data(data)
    mapping = writer._add_object(stream.flate_encode())
    for font in missing:
        font[NameObject("/ToUnicode")] = mapping
    with NamedTemporaryFile(dir=pdf_path.parent, delete=False) as output:
        name = Path(output.name)
        try:
            writer.write(output)
        except BaseException:
            name.unlink(missing_ok=True)
            raise
    name.chmod(pdf_path.stat().st_mode & 0o777)
    os.replace(name, pdf_path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--embed-gb1", type=Path, nargs=2, metavar=("CMAP", "PDF"),
                        help="attach the Adobe-GB1 Unicode map to the typeset Chinese PDF")
    args = parser.parse_args()
    if args.embed_gb1:
        embed_gb1(*args.embed_gb1)
    else:
        for lang in ("en", "zh-Hans"):
            (PAPER / (lang + ".tex")).write_text(make_tex(lang), encoding="utf-8")
