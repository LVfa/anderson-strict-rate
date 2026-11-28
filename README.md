# A strict numerical-radius bound for windowed Anderson acceleration

**LVfa · Preprint · First version 27 November 2026 · Revised 28 November 2026**

| Language | Manuscript | Typeset edition | XeLaTeX source |
| --- | --- | --- | --- |
| English | [Read on GitHub](paper/en.md) | [Download PDF](paper/en.pdf) | [en.tex](paper/en.tex) |
| 简体中文 | [在线阅读](paper/zh-Hans.md) | [下载 PDF](paper/zh-Hans.pdf) | [zh-Hans.tex](paper/zh-Hans.tex) |

For a finite real matrix $W$ with complex numerical radius $0<w=w(W)<1$, fix a memory $m\ge1$ for ordinary undamped Anderson acceleration. Let $\Lambda$ consist of the unit complex numbers $z$ for which $wz$ is an eigenvalue of $W$. The supremum of the asymptotic residual root factors over all nonzero real starting residuals is strictly below $w$ **if and only if** the following finite system has no solution.

$$
p_z\ge0,\qquad \sum_{z\in\Lambda}p_z=1,\qquad
\sum_{z\in\Lambda}p_z\cos(j\arg z)=w^j\quad(1\le j\le m).
$$

When the system is infeasible, constants $0<g<w$, $C\ge1$ and an integer $L\ge1$ depend only on $W,m$ and give

$$
\|r_k\|\le Cg^k\|r_0\|,\qquad
\|r_{k+L}\|\le\tfrac12 w^L\|r_k\|\qquad(k\ge0)
$$

for every start. When it is feasible, one real unit vector $v$ gives $r_k=W^kv$ and $\|r_k\|=w^k$ for every $k\ge0$, including the shorter startup windows. The first version treated $\rho(W)<w(W)$, when $\Lambda$ is empty. The revision also decides the case $\rho(W)=w(W)$.

In a three-dimensional example with $\rho(W)=w(W)=1/2<\|W\|$, the two contact angles of the numerical range carry the first moment, while the only actual peripheral phase is $+1$. Ordinary AA(1) has a uniform factor strictly below $1/2$. For the four-dimensional matrix in Lerman and Zhang's Remark S3.13, an explicit certificate gives $(18/25)(32/33)^{1/4}=0.714482352049\ldots$.

## Reproduce the Lean verification

Use **Lean 4.36.0** as specified in `formal/lean-toolchain`. The Lake manifest pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and records its transitive dependencies. With Elan and the dependencies available, run from the repository root.

```sh
sh scripts/check.sh --fresh
```

This builds the Lean project, queries the axioms of the headline results, and replays the boundary criterion and the four-dimensional results with the independent kernel checker. The checked axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Omitting `--fresh` runs the build and axiom checks. From `formal/`, the optional `lake exe cache get` retrieves Mathlib's precompiled files. The statements and axiom reports can also be inspected directly.

```sh
cd formal
lake env lean VerifyBoundary.lean
```

| Claim | Lean source |
| --- | --- |
| Supremum of the root limsups and the cosine moments on actual eigenphases, using the original matrix entries | [matrix_boundary_literal](formal/Anderson/BoundaryLiteral.lean) |
| Equality from startup, common geometric bound and raw-residual half block | [matrix_boundary_attains and matrix_boundary_uniform](formal/Anderson/BoundaryTheorem.lean) |
| Uniform contraction of normalized energy in $m+d+3$ steps in dimension $d$ | [matrix_boundary_energy_block](formal/Anderson/BoundaryFixedBlock.lean) |
| Actual residual recursion, startup indices and absorption at zero | [GeneralRun.lean](formal/Anderson/GeneralRun.lean) and [General.lean](formal/Anderson/General.lean) |
| Three-dimensional example, its contact set and peripheral spectrum | [Boundary.lean](formal/Anderson/Boundary.lean), [BoundaryExampleCore.lean](formal/Anderson/BoundaryExampleCore.lean) and [BoundaryExampleScales.lean](formal/Anderson/BoundaryExampleScales.lean) |
| Earlier $\rho<w$ theorem, explicit four-dimensional bound and rational four-step orbit | [General.lean](formal/Anderson/General.lean), [Asymptotic.lean](formal/Anderson/Asymptotic.lean) and [FourCycle.lean](formal/Anderson/FourCycle.lean) |

## Reproduce the manuscripts

The two Markdown files are the editable manuscripts. Python 3.9 or later regenerates both standalone XeLaTeX sources. The distributed PDFs were built with Tectonic 0.17.0, Unicode Math, Latin Modern and Fandol. For the Chinese PDF, the final command embeds a Unicode map so that PDF readers can recover searchable Chinese text. It uses pypdf (tested with 6.21.4) and Adobe-GB1-UCS2 version 9.000. Set `GB1_CMAP` to the map file in your Poppler data installation, commonly `/usr/share/poppler/cMap/Adobe-GB1/Adobe-GB1-UCS2`, or obtain that file from Adobe. Its SHA-256 is `368b40ec05568faf323cfbbddf23c60d566bbc88e366981eb6541b026381a3b8`. [Adobe character map](https://github.com/adobe-type-tools/mapping-resources-pdf/blob/master/pdf2unicode/Adobe-GB1-UCS2)

```sh
export SOURCE_DATE_EPOCH=1795824000
python3 scripts/typeset.py
tectonic --untrusted -Z deterministic-mode paper/en.tex
tectonic --untrusted -Z deterministic-mode paper/zh-Hans.tex
python3 scripts/typeset.py --embed-gb1 "$GB1_CMAP" paper/zh-Hans.pdf
```

In the verified build, the TeX bundle was cached locally and the Tectonic commands also used `--only-cached`. A second build with this toolchain and the same data reproduced both PDF hashes. A XeLaTeX installation with the same packages and fonts can also compile the sources. To verify the distributed files against [SHA256SUMS](SHA256SUMS), run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` from the repository root.

## Citation and permissions

**LVfa. *A strict numerical-radius bound for windowed Anderson acceleration*. Preprint, 27 November 2026, revised 28 November 2026.** The English and Simplified Chinese editions present the same results. [Citation metadata](CITATION.cff)

The original manuscripts, their typeset sources and PDFs carry CC BY 4.0. The original Lean proof and build and verification scripts carry MIT. [Licensing map](LICENSE.md) · [Third-party notices](THIRD-PARTY-NOTICES.md)
