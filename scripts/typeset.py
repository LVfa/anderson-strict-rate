#!/usr/bin/env python3
"""Generate the standalone XeLaTeX sources from the two repository manuscripts."""
# SPDX-License-Identifier: MIT
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"

ESC = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "#": r"\#",
       "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}"}

def plain(text):
    return "".join(ESC.get(c, c) for c in text)


TOKEN = re.compile(r"(\$[^\n$]+\$|" + chr(96) + r"[^" + chr(96) + r"]+" + chr(96)
                   + r"|\[[^\]\n]+\]\([^\s)]+\)|\*\*[^*]+\*\*|\*[^*]+\*)")

def inline(text):
    parts = []
    for token in TOKEN.split(text):
        if token.startswith("$") and token.endswith("$"):
            parts.append(token)
        elif token.startswith(chr(96)) and token.endswith(chr(96)):
            value = token[1:-1]
            if re.fullmatch(r"[a-f0-9]{40}", value):
                value = r"\allowbreak{}".join(value[i:i+8] for i in range(0, len(value), 8))
                parts.append(r"\texttt{" + value + "}")
            else:
                parts.append(r"\texttt{" + plain(value) + "}")
        elif token.startswith("[") and "](" in token and token.endswith(")"):
            label, url = token[1:-1].split("](", 1)
            if url.startswith("https://"):
                parts.append(r"\href{" + url + "}{" + plain(label) + "}")
            else:
                parts.append(r"\texttt{" + plain(label) + "}")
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
    preamble += (r"\hypersetup{pdftitle={" + title + "},pdfauthor={" + author + "}}\n"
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


if __name__ == "__main__":
    for lang in ("en", "zh-Hans"):
        (PAPER / (lang + ".tex")).write_text(make_tex(lang), encoding="utf-8")
