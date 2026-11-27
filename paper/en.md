# A strict numerical-radius bound for windowed Anderson acceleration

**LVfa**

Preprint · 27 November 2026

## Abstract

For a finite real matrix $W$, we study ordinary Anderson acceleration with a fixed sliding window. If the spectral radius of $W$ is strictly smaller than its complex numerical radius $w$, and $w<1$, then for every fixed memory $m\ge1$ the worst-case asymptotic residual factor is strictly below $w$. In fact, one block length $L$ reduces the Euclidean residual by a factor at most $w^L/2$ from every index of every run. A semidefinite energy produces a candidate sequence of windows with vanishing loss. Their limiting Gram matrices force full column rank, which allows the span relation inherited from the affine window to pass to the limit without any a priori bound on the mixing coefficients. The resulting segment of unaccelerated iteration contradicts a contracting power of $W/w$. For a four-dimensional matrix specified by Lerman and Zhang, an explicit two-step energy estimate gives the factor $(18/25)(32/33)^{1/4}$. The general theorem and the explicit estimate are formalized in Lean 4.

## 1. Iteration and result

Work on $\mathbb R^d$, $1\le d<\infty$, with the Euclidean norm. Fix an integer $m\ge1$ and a starting residual $r_0$. The ordinary undamped iteration with memory $m$ retains at most $m+1$ residuals and uses their minimum-norm affine combination.

$$
I_k=\{\max(0,k-m),\ldots,k\},\qquad
y_k=P_{\operatorname{aff}\{r_j:j\in I_k\}}(0),\qquad r_{k+1}=Wy_k.
$$

Here $P$ denotes Euclidean orthogonal projection. Thus $y_0=r_0$ and $r_1=Wr_0$. Affine coefficients sum to one and may be negative. The projected vector exists uniquely even when the minimizing coefficients do not. A zero residual stays in the next window, so projecting gives zero, and induction extends the run by zeros. For an affine fixed-point map $x\mapsto Wx+b$, taking residuals of the usual undamped Anderson update gives precisely this recursion, since the coefficients sum to one.

Let $W_{\mathbb C}$ be the entrywise complexification, with the usual Hermitian inner product, conjugate linear in its first argument. Set

$$
w(W)=\max_{\|z\|=1,\ z\in\mathbb C^d}|z^*W_{\mathbb C}z|,
\qquad \rho(W)=\max_{\lambda\in\sigma(W_{\mathbb C})}|\lambda|.
$$

For $r_0\ne0$ define

$$
\mathcal R(W,m;r_0)=\limsup_{k\to\infty}
\left(\frac{\|r_k\|}{\|r_0\|}\right)^{1/k}.
$$

A terminating run has factor zero.

**Theorem 1.** Suppose $\rho(W)<w=w(W)<1$. For each fixed memory $m\ge1$ there exist $0<g<w$, $C\ge1$ and an integer $L\ge1$, depending only on $(W,m)$, such that for every initial residual and every $k\ge0$ the first two bounds below hold. The last bound is their asymptotic consequence.

$$
\|r_k\|\le Cg^k\|r_0\|,\qquad
\|r_{k+L}\|\le \tfrac12 w^L\|r_k\|,\qquad
\sup_{r_0\ne0}\mathcal R(W,m;r_0)\le g<w.
$$

In particular, the normalized residual $\|r_k\|/(w^k\|r_0\|)$ tends to zero uniformly in $r_0\ne0$. The theorem gives one gap for the whole family of starting residuals. Even an individual strict factor for every start would by itself allow their supremum to equal $w$.

Anderson introduced the mixing method for nonlinear integral equations [1]. Walker and Ni [2] formulate Anderson acceleration for fixed-point iterations and relate the full-history linear method to GMRES. Toth and Kelley [3] analyze finite-memory convergence under contraction hypotheses. De Sterck, He and Krzysik [4] derive polynomial recurrences for windowed linear problems and analyze residual patterns. Garner, Lerman and Zhang [5] study the symmetric case. For the numerical-radius comparison, Lerman and Zhang [6, Theorem 5.1] give the ceiling $w$ for ordinary runs, with a residual estimate also valid for capped runs. Their Theorem 5.4 gives a common strict improvement if the contact angles of the numerical range support no probability measure with cosine moments $w^j$ for $1\le j\le m$. Their Theorem S3.10 implies that a scaled-periodic run reaching $w$ forces $\rho(W)=w$. Remark S3.13 singles out the remaining case with $\rho(W)<w$ and feasible contact moments, including the example in Section 5. Theorem 1 covers that case for ordinary runs. The comparison uses v1, the sole version listed in the arXiv submission history on 27 November 2026.

## 2. Projection and energy

Put $A=W/w$ and $u_k=w^{-k}y_k$, so $r_{k+1}=w^{k+1}Au_k$. For any retained residual $r_j$, the projection satisfies $\langle y_k,r_j-y_k\rangle=0$. Applying this at time $i+1$ to $r_{j+1}$, and using the affine representation at time $b+m+1$ gives the two window relations

$$
\begin{aligned}
\langle u_{i+1},Au_j\rangle
 &=w^{\,i-j}\|u_{i+1}\|^2
 &&(0\le j\le i,\ i-j\le m),\\
u_{b+m+1}&\in\operatorname{span}\{Au_b,\ldots,Au_{b+m}\}
 &&(b\ge0).
\end{aligned}
$$

For the second relation the retained indices run from $b+1$ through $b+m+1$; the nonzero powers of $w$ disappear upon taking the linear span. Both relations persist after shifting a sequence forward and multiplying every term by one real scalar. This fact allows estimates on tails without restarting the algorithm.

**Lemma 2 (energy certificate).** There is a real symmetric $S$ such that

$$
K=\begin{pmatrix}2I-S&-A^\top\\-A&S\end{pmatrix}\succeq0,\qquad
E(x)=\langle x,(2I-S)x\rangle.
$$

This is a form of Ando's numerical-radius criterion [7, 8]. We give the finite-dimensional construction used for the proof.

For a finite list of real vectors set

$$
Q_n(x_0,\ldots,x_n)
=2\sum_{j=0}^{n}\|x_j\|^2-2\sum_{j=0}^{n-1}\langle x_{j+1},Ax_j\rangle\ \ge0.
$$

To see the inequality, form $f(t)=\sum_{j=0}^n e^{ijt}x_j$. Pointwise, $\operatorname{Re}(e^{it}f^*Af)\le\|f\|^2$ because $w(A)=1$. Integration against $dt/(2\pi)$ over one period selects $j+1$ against $j$ on the left and equal frequencies on the right. There is no endpoint coupling.

Fix $x_0=x$ and minimize $Q_n$ over the remaining vectors. The minimum has the form $\langle x,S_nx\rangle$ with $S_0=2I$. Inductively the next minimum is

$$
\langle x,S_{n+1}x\rangle
=\min_y\left(2\|x\|^2-2\langle y,Ax\rangle+\langle y,S_ny\rangle\right).
$$

The expression in parentheses is nonnegative for every $x,y$ by the induction hypothesis and the inequality for $Q_{n+1}$. Varying $y$ along $\ker S_n$ gives $Ax\perp\ker S_n$, hence $Ax\in\operatorname{ran}S_n$. A minimizer is $S_n^\dagger Ax$, with $S_n^\dagger$ the inverse on the range and zero on its orthogonal complement. This proves attainment and yields a real symmetric $S_{n+1}=2I-A^\top S_n^\dagger A$. Appending a zero to a list shows $0\preceq S_{n+1}\preceq S_n\preceq2I$. In finite dimension the quadratic forms converge, and polarization gives a limiting matrix $S$. Bounding the minimum by its value at any fixed $y$ and passing to the limit gives $K\succeq0$.

In particular, for every pair of consecutive normalized mixed residuals,

$$
0\le E(x)\le2\|x\|^2,\qquad
\|Ax\|^2\le2E(x),\qquad
E(u_i)-E(u_{i+1})=
\left\langle (u_i,u_{i+1}),K(u_i,u_{i+1})\right\rangle.
$$

Indeed, test the certificate at $(x,Ax/2)$ and use $S\preceq 2I$ for the middle bound. The last identity follows from the first window relation at $j=i$. Cauchy–Schwarz also gives $\|u_{i+1}\|\le\|Au_i\|$. Since $\rho(A)<1$, the complex Gelfand formula gives a positive integer $p$ with $\|A_{\mathbb C}^{\,p}\|<1$. Its restriction to the isometrically embedded real space has $\|A^p\|<1$.

## 3. A finite block and its limiting windows

**Lemma 3.** Fix any positive integer $p$ with $\|A^p\|<1$. For $N=m+p+2$ there is a single $0<\eta<1$ such that every sequence satisfying the two window relations of Section 2 obeys

$$
E(u_{k+N})\le\eta E(u_k)\qquad(k\ge0),\qquad N=m+p+2.
$$


**Proof.** First normalize the initial energy to one. If no common $\eta$ works at index zero, choose sequences satisfying the window relations, indexed by $\nu$, for which $E(u_N^{(\nu)})\to1$. Monotonicity forces every intermediate energy to tend to one. The first vector can be unbounded because $E$ is semidefinite. Each successor satisfies $\|u_{j+1}^{(\nu)}\|^2\le2E(u_j^{(\nu)})\le2$. Extract a common subsequence of the finite list from $u_1^{(\nu)}$ through $u_N^{(\nu)}$. Denote its limits by $e_j$, indexed with $e_0=\lim_\nu u_1^{(\nu)}$. Then $E(e_j)=1$ for $0\le j\le m+p+1$. Orthogonality passes to the limit by continuity.

On every consecutive pair the quadratic form of $K$ vanishes. A positive semidefinite matrix kills every vector at which its quadratic form vanishes. Consequently

$$
Ae_j=S e_{j+1},\qquad A^\top e_{j+1}=(2I-S)e_j
\qquad(0\le j\le m+p).
$$

Taking the inner product of the first equation with $e_{j+1}$ gives $\langle e_{j+1},Se_{j+1}\rangle=\|e_{j+1}\|^2$. Its unit energy now gives $\|e_{j+1}\|=1$. This argument covers indices starting at 1.

Fix $0\le b<p$. Write $f_i=e_{b+i+1}$, $0\le i\le m$, and $V=\operatorname{span}\{f_0,\ldots,f_m\}$. For $0\le j\le i\le m$, apply the two kernel equations and the window inner products to obtain

$$
\begin{aligned}
\langle f_i,Sf_j\rangle
 &=\langle e_{b+i+1},Ae_{b+j}\rangle=w^{\,i-j},\\
\langle f_i,(2I-S)f_j\rangle
 &=\langle e_{b+i+2},Ae_{b+j+1}\rangle=w^{\,i-j}.
\end{aligned}
$$

The largest index used is $b+m+2\le m+p+1$. Adding the two identities and using symmetry gives $\langle f_i,f_j\rangle=w^{|i-j|}=\langle f_i,Sf_j\rangle$ for all $i,j$. To see independence, note that for $i\ge1$, $f_i-wf_{i-1}$ is orthogonal to every earlier column and has squared norm $1-w^2>0$. The first column has unit norm. The second Gram identity gives $P_V S|_V=I_V$. Thus $S$ is injective on $V$ and the columns $Ae_{b+j}=Sf_j$ are independent.

We now pass the span relation to the limit. If columns $a_0^{(\nu)},\ldots,a_m^{(\nu)}$ converge to independent columns $a_0,\ldots,a_m$, and $z^{(\nu)}$ in their respective spans converges to $z$, then $z$ belongs to the limiting span. Otherwise $(a_0,\ldots,a_m,z)$ is independent. Its Gram determinant is positive and stays positive for all sufficiently large $\nu$, contradicting the dependence of the augmented columns at every $\nu$. This argument uses no estimates on coefficients. Applied to the shifted windows with limit columns $Ae_{b+j}$, it gives $x=e_{b+m+1}\in S(V)$. Also $x=f_m\in V$. Take $v\in V$ with $Sv=x$. Projecting onto $V$ gives $v=x$, hence $Sx=x$. The first kernel equation therefore gives $e_{b+m+1}=Ae_{b+m}$.

Iterating for $b=0,\ldots,p-1$ yields $e_{m+p}=A^p e_m$. Both vectors have norm one since $m\ge1$, contradicting $\|A^p\|<1$. This proves a common $\eta$ on the energy-one slice. For a tail starting at $k$ with positive energy, shift the sequence and divide by $\sqrt{E(u_k)}$. For zero energy, monotonicity gives the bound directly. This proves Lemma 3.

## 4. Returning to the residual norm

Iterating Lemma 3 and using monotonicity between block endpoints gives $E(u_n)\le\eta^{\lfloor n/N\rfloor}E(u_0)$. Combining $u_0=r_0$, $\|Au_n\|^2\le2E(u_n)$ and $E(u_0)\le2\|r_0\|^2$ gives

$$
\|r_{n+1}\|\le 2w^{n+1}\eta^{\lfloor n/N\rfloor/2}\|r_0\|,\qquad
d_*=\eta^{1/(2N)},\quad g=wd_*,\quad C=2d_*^{-N}.
$$

Since $N\lfloor n/N\rfloor\ge n+1-N$, this gives $\|r_k\|\le Cg^k\|r_0\|$, including $k=0$. Taking $k$th roots gives the common asymptotic bound.

For the raw block, choose any integer $q\ge1$ with $\eta^q<1/16$ and set $L=Nq+1$. Starting the energy estimate at any $k$ gives $\|Au_{k+Nq}\|^2\le4\eta^q\|u_k\|^2$. Multiplication by $w^{k+Nq+1}$ after taking square roots gives the bound $w^L\|y_k\|/2\le w^L\|r_k\|/2$. The last inequality holds because $r_k$ belongs to the affine window. This proves Theorem 1.

## 5. An explicit four-dimensional bound

Consider the example in [6, Remark S3.13],

$$
B=\begin{pmatrix}a&2a\\0&a\end{pmatrix},\qquad
W=B\oplus(-B),\qquad a=9/25,\qquad m=1.
$$

For a complex unit pair $(s,t)$, its Rayleigh value for $B$ is $a+2a\bar s t$. The possible $\bar s t$ fill the disk of radius $1/2$. Thus $w(B)=2a$, and direct sums take the maximum of the component radii, so $w=18/25$. The eigenvalues give $\rho(W)=a$ and the singular values give $\|W\|=a(1+\sqrt2)<7/8$. The two contact angles $0,\pi$ carry the first cosine moment $w$ with masses $(1+w)/2,(1-w)/2$.

**Proposition 4.** The uniform bound for this AA(1) example admits the explicit value

$$
\sup_{r_0\ne0}\mathcal R(W,1;r_0)
\le \frac{18}{25}\left(\frac{32}{33}\right)^{1/4}
=0.714482352049\ldots<\frac{18}{25}.
$$

**Proof.** Reorder the four coordinates as $(1,3,2,4)$, write a vector as $(x,z)\in\mathbb R^2\oplus\mathbb R^2$ and set $J=\operatorname{diag}(1,-1)$. Then $A(x,z)=(J(x/2+z),Jz/2)$. On any nonterminated step write $h=y_i$, $d=Wh-r_i$ and $y_{i+1}=(1-t)Wh+t r_i$. Orthogonality gives $\langle h,r_i\rangle=\|h\|^2$ and the real Rayleigh bound gives

$$
-\langle h,d\rangle\ge(1-w)\|h\|^2,\qquad
|t|=\frac{|\langle Wh,d\rangle|}{\|d\|^2}
\le\frac{\|W\|}{1-w}\le\frac{25}{8}.
$$

For $h\ne0$ the denominator is positive by the first inequality. For $h=0$ the next residual is zero and the recursion continues by zero.

For $u=(x,z)$, $v=(x',z')$ let $F(u)=\|x\|^2+3\|z\|^2$, $Lu=x-z$, $Mu=x-3z$ (the letter $L$ in this proof denotes a linear map). Put

$$
D(u,v)=\|x'-Jx\|^2+2\|x'-Jz\|^2+\|z'-Jz\|^2.
$$

Expanding and using $\langle v,Au\rangle=\|v\|^2$ gives $F(u)-F(v)=D(u,v)$. Weighted Cauchy–Schwarz applied to the differences in $D$ gives both $\|Lu\|^2,\|Lv\|^2\le(3/2)D(u,v)$. For a consecutive normalized triple $u=u_i,v=u_{i+1},s=u_{i+2}$, the actual affine update and $MA=JL/2$ give

$$
s=(1-t)Av+(t/w)Au,\qquad
Ms=\tfrac12(1-t)JLv+\tfrac{t}{2w}JLu.
$$

Here $t$ is the coefficient of the older residual at step $i+2$. The bound above gives $(|1-t|+|t|/w)/2\le17/4$. Consequently $\|Ms\|^2\le(867/32)D(u,v)$, while $\|Ls\|^2\le(3/2)D(v,s)$. Expressing $F$ in the two differences and using $3ab\le18a^2+b^2/8$ yields

$$
\begin{aligned}
F(s)&=3\|Ls\|^2-3\langle Ls,Ms\rangle+\|Ms\|^2\\
&\le21\|Ls\|^2+\tfrac98\|Ms\|^2\\
&\le\tfrac{63}{2}D(v,s)+\tfrac{7803}{256}D(u,v)\\
&\le32\,[F(u)-F(s)].
\end{aligned}
$$

Thus $F(u_{i+2})\le(32/33)F(u_i)$. Iterating over pairs of steps, recalling that $F$ is a squared norm and that $r_{k+1}=w^{k+1}Au_k$, gives the fourth root in Proposition 4. For example, $\|Au\|^2\le(2/3)F(u)$ follows from the displayed formula for $A$ by completing squares. The decimal is for reference. The inequality uses only exact constants.

One trajectory can be computed in rationals. For $r_0=(1,0,1,0)$ in the original order, let $t_j$ be the coefficient of $r_{j-1}$ in $y_j$. Substitution into $t_j=\langle r_j,r_j-r_{j-1}\rangle/\|r_j-r_{j-1}\|^2$ gives

$$
(t_1,t_2,t_3,t_4)=
\left(\frac{81}{706},0,-\frac{81}{544},0\right),\qquad
r_4=c r_0,\quad r_5=c r_1,\quad c=\frac{6561}{441250}.
$$

The projection is homogeneous under a common nonzero scalar, so the window pair repeats up to $c$ every four steps. Its root factor $c^{1/4}=0.3491976640\ldots$ concerns this starting vector. The upper bound in Proposition 4 applies to every start, and does not determine the exact worst-case factor.

## 6. Scope and formal verification

The results concern exact arithmetic, finite-dimensional real matrices, and unrestricted affine least squares in the Euclidean norm. A prescribed memory $m$ is held fixed, and both $g$ and $L$ may depend on $W,m$. The general proof establishes existence through compactness. It allows $\|W\|\ge1$ and imposes no upper bound on the coefficients. It gives a comparison with $w(W)$. The factor can exceed $\rho(W)$, as illustrated in [6, Example 5.3]. Damping, coefficient caps, inexact solves, nonlinear maps, and the boundary $\rho(W)=w(W)$ require separate analysis.

The accompanying Lean sources define the actual iteration by affine projection, with separate declarations for the startup window and absorption at zero. The general statements use the complexified numerical radius and Mathlib's complex matrix spectral radius. All Lean filenames below are under `formal/Anderson/`.

- The iteration, residual restoration and stopping convention are in [GeneralRun.lean](../formal/Anderson/GeneralRun.lean). The full statement `matrix_AA_uniform`, the strict bound `matrix_AA_strict`, the Euclidean bound `matrix_AA_residual_block`, `window_indices` and `rootFactor_of_zero` are in [General.lean](../formal/Anderson/General.lean).
- The Fourier inequality, the real Ando certificate and the contracting power are in [GeneralFourier.lean](../formal/Anderson/GeneralFourier.lean), [GeneralStorage.lean](../formal/Anderson/GeneralStorage.lean) and [GeneralSpectrum.lean](../formal/Anderson/GeneralSpectrum.lean).
- The energy, Gram argument, full-rank limit, finite rigidity, uniform energy block and root estimate are in [GeneralEnergy.lean](../formal/Anderson/GeneralEnergy.lean), [GeneralGram.lean](../formal/Anderson/GeneralGram.lean), [GeneralLimit.lean](../formal/Anderson/GeneralLimit.lean), [GeneralRigidity.lean](../formal/Anderson/GeneralRigidity.lean), [GeneralCompact.lean](../formal/Anderson/GeneralCompact.lean) and [GeneralRate.lean](../formal/Anderson/GeneralRate.lean).
- The coordinate certificate, connection to AA(1), and exact fourth-root bound are in [Certificate.lean](../formal/Anderson/Certificate.lean), [Iteration.lean](../formal/Anderson/Iteration.lean) and [Asymptotic.lean](../formal/Anderson/Asymptotic.lean). The rational cycle is checked in [FourCycle.lean](../formal/Anderson/FourCycle.lean). Proposition 4's proof uses a shorter quadratic estimate with the same loss constant.

The toolchain is Lean 4.36.0 with Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The axiom reports for the main general statements and the four-dimensional estimate contain `propext`, `Classical.choice` and `Quot.sound`. Build and inspection commands appear in the [repository README](../README.md).

## References

1. D. G. Anderson. Iterative Procedures for Nonlinear Integral Equations. *Journal of the ACM* 12 (1965), 547–560. [Publisher](https://doi.org/10.1145/321296.321305)
2. H. F. Walker and P. Ni. Anderson Acceleration for Fixed-Point Iterations. *SIAM Journal on Numerical Analysis* 49 (2011), 1715–1735. [Publisher](https://doi.org/10.1137/10078356X)
3. A. Toth and C. T. Kelley. Convergence Analysis for Anderson Acceleration. *SIAM Journal on Numerical Analysis* 53 (2015), 805–819. [Publisher](https://doi.org/10.1137/130919398)
4. H. De Sterck, Y. He and O. A. Krzysik. Anderson Acceleration as a Krylov Method with Application to Convergence Analysis. *Journal of Scientific Computing* 99 (2024), article 12. [Publisher](https://doi.org/10.1007/s10915-024-02464-x)
5. C. Garner, G. Lerman and T. Zhang. Improved Convergence Factor of Windowed Anderson Acceleration for Symmetric Fixed-Point Iterations. *SIAM Journal on Numerical Analysis* 64 (2026), 1891–1922. [Publisher](https://doi.org/10.1137/24M1643591) · [Author manuscript](https://arxiv.org/abs/2311.02490v3)
6. G. Lerman and T. Zhang. When Windowed Anderson Acceleration Converges Faster. arXiv:2610.30073v1 (2026). [Version record](https://arxiv.org/abs/2610.30073) · [Full text](https://arxiv.org/html/2610.30073v1)
7. T. Ando. Structure of operators with numerical radius one. *Acta Scientiarum Mathematicarum (Szeged)* 34 (1973), 11–15. [Journal archive](https://acta.bibl.u-szeged.hu/14381/)
8. R. Bhatia and T. Jain. The numerical radius and positivity of block matrices. *Linear Algebra and its Applications* 656 (2023), 463–482. [Publisher](https://doi.org/10.1016/j.laa.2022.10.009)

© 2026 LVfa. This manuscript is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
