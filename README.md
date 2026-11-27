# A strict numerical-radius bound for windowed Anderson acceleration

**LVfa · Preprint · 27 November 2026**

| Language | Manuscript | Typeset edition | XeLaTeX source |
| --- | --- | --- | --- |
| English | [Read on GitHub](paper/en.md) | [Download PDF](paper/en.pdf) | [en.tex](paper/en.tex) |
| 简体中文 | [在线阅读](paper/zh-Hans.md) | [下载 PDF](paper/zh-Hans.pdf) | [zh-Hans.tex](paper/zh-Hans.tex) |

For a real finite matrix with $\rho(W)<w(W)<1$ and any fixed $m\ge1$, ordinary undamped AA($m$) has one asymptotic upper bound $g<w(W)$ for all initial residuals. The numerical radius is taken on the complexification. One positive integer $L$ also works for every initial residual and every index $k$, giving $\|r_{k+L}\|\le w(W)^L\|r_k\|/2$. For the four-dimensional example in Lerman and Zhang's Remark S3.13, a separate certificate gives $(18/25)(32/33)^{1/4}$.

## Reproduce the Lean verification

Use the Lean toolchain declared in `formal/lean-toolchain`. The Lake manifest pins Mathlib and its transitive Git dependencies. On a fresh checkout with Elan and network access for these dependencies, run these commands from the repository root.

```sh
cd formal
lake --version
lake exe cache get
lake build
lake env lean Anderson/General.lean
lake env lean Anderson/Asymptotic.lean
lake env lean Anderson/FourCycle.lean
```

The binary cache is optional. `lake build` can compile dependencies from source. The checked toolchain is **Lean 4.36.0**. Mathlib's revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| Claim | Public Lean declaration |
| --- | --- |
| Theorem 1 with the same $g$ in the pointwise and asymptotic bounds | [Anderson.General.matrix_AA_uniform](formal/Anderson/General.lean) |
| Strict worst-case factor and raw-residual half block | [Anderson.General.matrix_AA_strict and matrix_AA_residual_block](formal/Anderson/General.lean) |
| Full-rank limit and fixed-length energy contraction | [mem_span_of_tendsto_window](formal/Anderson/GeneralLimit.lean) and [uniform_block_at_power](formal/Anderson/GeneralCompact.lean) |
| Explicit four-dimensional bound | [Anderson.anderson_four_dimensional](formal/Anderson/Asymptotic.lean) |
| Rational four-step scaling orbit | [Anderson.rational_four_cycle](formal/Anderson/FourCycle.lean) |

For kernel replay from an empty environment, run the following in `formal/`. Each command checks the named module and the declarations it imports. The two targets jointly cover the general and four-dimensional proofs.

```sh
lake env leanchecker --fresh Anderson.General
lake env leanchecker --fresh Anderson.FourCycle
```

From the repository root, `sh scripts/check.sh` runs the default build and checks the axiom reports for seven declarations. Add `--fresh` to replay both kernel targets. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. The mathematical proof treats arbitrary window rank, the shorter startup window and absorption at zero.

## Reproduce the manuscripts

The two Markdown files are the editable texts. Python 3.9 or later regenerates the standalone XeLaTeX sources. The PDF builds use Tectonic 0.17.0 with Unicode Math, Latin Modern and Fandol. Run these commands from the repository root.

```sh
python3 scripts/typeset.py
tectonic paper/en.tex
tectonic paper/zh-Hans.tex
```

A XeLaTeX installation with the same packages and fonts can also compile either source. [SHA256SUMS](SHA256SUMS) gives the SHA-256 of each distributed file except the manifest itself. To verify the downloaded tree, use `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` from the repository root.

## Citation and permissions

Please cite the preprint as **LVfa. A strict numerical-radius bound for windowed Anderson acceleration. Preprint, 27 November 2026.** Machine-readable metadata is in [CITATION.cff](CITATION.cff).

The original manuscripts, their XeLaTeX sources and their PDFs carry CC BY 4.0. The original Lean proof and the original build tooling carry MIT. The [licensing map](LICENSE.md) gives the precise scope and attribution. [Third-party notices](THIRD-PARTY-NOTICES.md) identify the dependencies and embedded font families.
