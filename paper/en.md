# A strict numerical-radius bound for windowed Anderson acceleration

**LVfa**

Preprint · First version 27 November 2026 · Revised 28 November 2026

## Abstract

For a finite real matrix $W$ with complex numerical radius $0<w<1$, ordinary Anderson acceleration with fixed memory $m\ge1$ has a worst-case asymptotic residual factor strictly below $w$ exactly when no probability distribution on the phases of the eigenvalues of modulus $w$ has cosine moments $w^j$ for $1\le j\le m$. These moment constraints form a finite linear feasibility problem. If the system is feasible, a real initial residual reproduces fixed-point iteration with norm exactly $w^k$ at every step. If it is infeasible, every run satisfies a common geometric bound and a common strict block estimate in the Euclidean residual norm. The proof obtains an invariant orthogonal restriction from a finite sequence of limiting windows on which a semidefinite energy is constant. A three-dimensional example distinguishes the eigenvalue test from a test on numerical-range contacts. For a four-dimensional example of Lerman and Zhang, an explicit bound is $(18/25)(32/33)^{1/4}$. Lean 4 formalizations accompany both the general theorem and the examples.

## 1. Iteration and result

Work on $\mathbb R^d$, $1\le d<\infty$, with the Euclidean norm. Fix an integer $m\ge1$ and a starting residual $r_0$. The ordinary undamped iteration with memory $m$ retains at most $m+1$ residuals and uses their minimum-norm affine combination.

$$
I_k=\{\max(0,k-m),\ldots,k\},\qquad
y_k=P_{\operatorname{aff}\{r_j:j\in I_k\}}(0),\qquad r_{k+1}=Wy_k.
$$

Here $P$ denotes Euclidean orthogonal projection. Thus $y_0=r_0$ and $r_1=Wr_0$. Affine coefficients sum to one and may be negative. The projected vector exists uniquely even when the minimizing coefficients do not. A zero residual stays in the next window, so projecting gives zero, and induction extends the run by zeros. For an affine fixed-point map $x\mapsto Wx+b$, taking residuals of the usual undamped Anderson update gives precisely this recursion, since the coefficients sum to one. Under the hypothesis $w(W)<1$, the inequality $\rho(W)\le w(W)$ makes $I-W$ invertible, so every real $r_0$ can arise from an initial iterate.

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

A terminating run has factor zero. Write $\mathcal R_*(W,m)=\sup_{r_0\ne0}\mathcal R(W,m;r_0)$. For $0<w=w(W)<1$, form the finite set

$$
\Lambda=\{z\in\mathbb C: |z|=1,\; wz\in\sigma(W_{\mathbb C})\}.
$$

Take one variable for each distinct $z\in\Lambda$. Consider the following linear system, denoted by (M).

$$
p_z\ge0,\qquad
\sum_{z\in\Lambda}p_z=1,\qquad
\sum_{z\in\Lambda}p_z\operatorname{Re}(z^j)=w^j
\quad(1\le j\le m).
$$

Since $\operatorname{Re}(z^j)=\cos(j\arg z)$, these are cosine moments. The mass equation makes (M) infeasible if $\Lambda$ is empty.

**Theorem 1.** Let $0<w=w(W)<1$ and fix $m\ge1$. Then

$$
\mathcal R_*(W,m)<w
\quad\Longleftrightarrow\quad
\text{system (M) is infeasible}.
$$

In the infeasible case, there exist $0<g<w$, $C\ge1$ and an integer $L\ge1$, depending only on $(W,m)$, such that for every real initial residual and every $k\ge0$,

$$
\|r_k\|\le Cg^k\|r_0\|,\qquad
\|r_{k+L}\|\le\tfrac12 w^L\|r_k\|,\qquad
\mathcal R_*(W,m)\le g.
$$

In the feasible case, there is a real unit vector $v$ such that the run from $r_0=v$ has $r_k=W^kv$ and $\|r_k\|=w^k$ for every $k\ge0$. Its root factor equals $w$ and attains the supremum.

**Spectral-gap corollary.** If $\rho(W)<w(W)<1$, then $\Lambda$ is empty, so the uniform strict bounds hold for every fixed $m\ge1$. In particular $\|r_k\|/(w^k\|r_0\|)$ tends to zero uniformly over nonzero starts. The geometric estimate supplies one strict factor for all runs. Pointwise strict root factors alone could have supremum $w$, and convergence of the normalized residual to zero could occur at a subexponential rate.

Anderson introduced the mixing method for nonlinear integral equations [1]. Walker and Ni [2] formulate Anderson acceleration for fixed-point iterations and relate the full-history linear method to GMRES. Toth and Kelley [3] analyze finite-memory convergence under contraction hypotheses. De Sterck, He and Krzysik [4] derive polynomial recurrences for windowed linear problems and analyze residual patterns. Garner, Lerman and Zhang [5] study the symmetric case.

Lerman and Zhang [6, Theorem 4.1] obtain an exact eigenphase test at the scale $q=\|W\|\in(0,1)$, including a strict raw-residual block or exact reproduction of fixed-point iteration. The benchmark coincides with ours when $q=w$. Their Theorem 5.1 gives the numerical-radius ceiling, with a residual estimate also valid for capped runs. At scale $w$, their Theorem 5.4 gives uniform strict improvement when the moments are infeasible on the entire set of numerical-range contacts with the circle of radius $w$. That set contains the points $wz$ for $z\in\Lambda$ and may contain others.

Theorem S3.7 of [6] gives exact reproduction on an invariant subspace where $W=wU$, $U$ is orthogonal and its phases carry the required moments. Theorem S3.10 establishes the corresponding finite-order structure for scaled-periodic runs attaining $w$. Remark S3.13 gives the four-dimensional example in Section 5 with $\rho(W)<w$ and feasible contact moments. The finite-block argument below applies to all runs and produces an actual invariant orthogonal restriction when a uniform gap fails. We compare with arXiv v1, the only version listed on 28 November 2026.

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

Indeed, test the certificate at $(x,Ax/2)$ and use $S\preceq 2I$ for the middle bound. The last identity follows from the first window relation at $j=i$. Cauchy–Schwarz also gives $\|u_{i+1}\|\le\|Au_i\|$. Energy monotonicity now yields a global residual estimate. For $n\ge0$,

$$
\|r_{n+1}\|^2=w^{2(n+1)}\|Au_n\|^2
\le2w^{2(n+1)}E(u_0)
\le4w^{2(n+1)}\|r_0\|^2.
$$

Consequently $\|r_k\|\le2w^k\|r_0\|$ for all $k\ge0$, and $\mathcal R_*(W,m)\le w$. This estimate uses only $w>0$ and the ordinary projection rule.

## 3. A finite block and its limiting windows

**Lemma 3.** If (M) is infeasible, set $p=d+1$ and $N=m+p+2=m+d+3$. There is a single $0<\eta<1$ such that every sequence satisfying the two window relations of Section 2 obeys

$$
E(u_{k+N})\le\eta E(u_k)\qquad(k\ge0).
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

The Gram window at $b=0$ has $m+1$ independent vectors in $\mathbb R^d$. If $m\ge d$, this is already a contradiction. Suppose then that $m<d$. Set $v=e_{m+1}$ and $x_i=e_{m+1+i}$ for $0\le i\le d$. Applying the preceding argument at offsets $b=0,\ldots,d$ gives

$$
Sx_i=x_i\quad(0\le i\le d),\qquad
Ax_i=x_{i+1}\quad(0\le i<d).
$$

In particular $x_i=A^iv$ through $i=d$. For $0\le i<d$, apply the second kernel equation at $j=m+1+i$. It gives $A^\top A x_i=(2I-S)x_i=x_i$. Define the cyclic subspace

$$
V_c=\operatorname{span}\{v,Av,\ldots,A^{d-1}v\}.
$$

To see that $V_c$ is invariant, choose the first $t\le d$ at which $A^tv$ lies in the span of the earlier powers. Such a $t$ exists by dimension. That earlier span maps into itself, contains $v$ since $\|v\|=1$, and therefore contains every power applied to $v$. It equals $V_c$. As $A^\top A$ fixes each generator of $V_c$, the restriction $A|_{V_c}$ preserves inner products. An isometry of a finite-dimensional space into itself is onto. Thus the restriction is orthogonal.

The offset $b=m$ is available since $m<d<p$. Its Gram entries with indices $(j,0)$ give

$$
\langle v,A^jv\rangle=\langle e_{m+1},e_{m+j+1}\rangle=w^j
\qquad(1\le j\le m).
$$

Complexify $V_c$. Its restricted operator $U$ is unitary. Each eigenvalue $z$ of $U$ has modulus one, and its eigenvector is also an eigenvector of $A_{\mathbb C}$, so $z\in\Lambda$. For each such $z$ let $P_z$ be the orthogonal projection onto its eigenspace and let $p_z=\|P_zv\|^2$, setting all other weights on $\Lambda$ to zero. The unitary spectral theorem gives $\sum_z p_z=\|v\|^2=1$ and

$$
\langle v,A^jv\rangle
=\operatorname{Re}\langle v,U^jv\rangle_{\mathbb C}
=\sum_z p_z\operatorname{Re}(z^j).
$$

These weights solve (M), contradicting the hypothesis. We have obtained a common $\eta$ on the energy-one slice. For a tail starting at $k$ with $E(u_k)>0$, shift the sequence by $k$ and divide by $\sqrt{E(u_k)}$. Both window relations are preserved. If $E(u_k)=0$, all subsequent energies are zero by monotonicity. This proves Lemma 3.

## 4. Strict rates and equality trajectories

**Infeasible moments.** Iterating Lemma 3 and using monotonicity between block endpoints gives $E(u_n)\le\eta^{\lfloor n/N\rfloor}E(u_0)$. Combining $u_0=r_0$, $\|Au_n\|^2\le2E(u_n)$ and $E(u_0)\le2\|r_0\|^2$ gives

$$
\|r_{n+1}\|\le 2w^{n+1}\eta^{\lfloor n/N\rfloor/2}\|r_0\|,\qquad
d_*=\eta^{1/(2N)},\quad g=wd_*,\quad C=2d_*^{-N}.
$$

Since $N\lfloor n/N\rfloor\ge n+1-N$, this gives $\|r_k\|\le Cg^k\|r_0\|$, including $k=0$. Taking $k$th roots gives the common asymptotic bound.

For the raw block, choose any integer $q\ge1$ with $\eta^q<1/16$ and set $L=Nq+1$. Starting the energy estimate at any $k$ gives $\|Au_{k+Nq}\|^2\le4\eta^q\|u_k\|^2$. Multiplication by $w^{k+Nq+1}$ after taking square roots gives the bound $w^L\|y_k\|/2\le w^L\|r_k\|/2$. The last inequality holds because $r_k$ belongs to the affine window.

**Feasible moments.** Suppose (M) has weights $p_z$, and write $T=A_{\mathbb C}$. Each phase eigenspace at $|z|=1$ reduces $T$. Indeed, the numerical-radius inequality implies that the Hermitian matrix

$$
H_z=I-\tfrac12(\bar z T+zT^*)
$$

is positive semidefinite. If $Th=zh$, then $\langle h,H_zh\rangle_{\mathbb C}=0$, hence $H_zh=0$ and $T^*h=\bar z h$. For $Tg=ug$ this gives $u\langle h,g\rangle_{\mathbb C}=z\langle h,g\rangle_{\mathbb C}$. Eigenspaces corresponding to distinct unit phases are therefore orthogonal.

Because $W$ is real, $\Lambda$ is closed under conjugation. Replace the given weights by $a_z=(p_z+p_{\bar z})/2$. This preserves the mass and every cosine moment, including when only one member of a conjugate pair initially has positive weight. For each $z$ with $a_z>0$, choose a unit eigenvector $h_z$. Choose $h_{\bar z}=\bar h_z$ for each nonreal pair, and choose $h_z$ real when $z=\pm1$. These choices are possible by conjugation, taking a nonzero real or imaginary part of an eigenvector at a real eigenvalue. The unit vectors chosen for distinct phases are orthogonal. Consequently the vector

$$
v=\sum_{a_z>0}\sqrt{a_z}\,h_z
$$

is fixed by conjugation and is a real unit vector. Writing $v_i=A^iv$, orthogonality of the modes gives for all $i,j\ge0$

$$
\langle v_i,v_{i+j}\rangle
=\sum_z a_z\operatorname{Re}(z^j).
$$

In particular $\|v_i\|=1$, and the right-hand side equals $w^j$ for $1\le j\le m$. Let $R_k=w^kv_k$. For every $t\in I_k$, including all startup windows,

$$
\langle R_k,R_t\rangle
=w^{k+t}\langle v_t,v_k\rangle
=w^{k+t}w^{k-t}=w^{2k}=\|R_k\|^2.
$$

Thus $R_k$ belongs to the affine window of $R_t$ and is orthogonal to its direction space, which is spanned by the differences $R_t-R_k$. The minimum-norm point of that window is $R_k$. Starting with $r_0=v$, induction gives $y_k=r_k=R_k$ and $r_{k+1}=WR_k=R_{k+1}$ at every step. In particular $r_1=Wv$, and the argument permits repeated or dependent vectors in the window. Hence the root factor equals $w$. The ceiling in Section 2 identifies it with $\mathcal R_*(W,m)$ and completes the proof of Theorem 1.

## 5. Two examples

**A three-dimensional separation.** Let $m=1$ and set

$$
W=[1/2]\oplus
\begin{pmatrix}-1/4&-1/2\\0&-1/4\end{pmatrix}.
$$

On a complex unit pair $(s,t)$ the second block has Rayleigh value $-1/4-\bar s t/2$. Since $\bar s t$ fills the disk of radius $1/2$, the block has numerical range the disk of radius $1/4$ centered at $-1/4$. The direct sum has numerical range the convex hull of this disk and $1/2$ by splitting a unit vector between the two blocks. The block disk touches the circle $|z|=1/2$ only at $-1/2$. Strict convexity of the closed disk $|z|\le1/2$ puts each open segment from $1/2$ to the block disk in its interior. Thus $w=1/2$, and its only contact points are $1/2$ and $-1/2$. The masses $3/4,1/4$ at phases $+1,-1$ give first cosine moment $1/2$ on the contact set.

The eigenvalues are $1/2$ and $-1/4$. Hence $\rho(W)=w$, $\Lambda=\{1\}$, and every probability distribution on $\Lambda$ has first cosine moment $1$. Theorem 1 gives $\mathcal R_*(W,1)<1/2$, with normalized energy block length $N=7$. The third coordinate vector satisfies $\|We_3\|^2=5/16>1/4$, so an estimate at the operator-norm scale uses a larger benchmark. The value of $\eta$ for this example and the optimal root factor are not computed here.

**The four-dimensional example.** Consider the example in [6, Remark S3.13],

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

The theorem concerns exact arithmetic, finite real matrices, the Euclidean inner product and an unrestricted affine least-squares problem with fixed memory. It requires $0<w(W)<1$ and permits $\|W\|\ge1$. The strict bound compares with $w(W)$. The root factor can exceed $\rho(W)$, as in [6, Example 5.3]. The proof gives $N=m+d+3$ for the normalized energy and $L=Nq+1$ for the raw residual, where $\eta^q<1/16$. Compactness establishes the existence of $\eta=\eta(W,m)\in(0,1)$ for the chosen certificate. Determining the best factor or a numerical margin for general input is a further problem. Damping, coefficient caps, approximate least-squares solves and nonlinear updates fall outside Theorem 1.

The Lean development uses a finite real matrix and its entrywise complexification. All modules linked below are under `formal/Anderson/`. The formalization of the converse groups a conjugate pair by its real part and combines the two weights, which gives the same real moments as symmetrization in Section 4.

- The recurrence, projection, startup window and zero extension are in [GeneralRun.lean](../formal/Anderson/GeneralRun.lean) and [General.lean](../formal/Anderson/General.lean). Natural-number subtraction repeats $r_0$ in the short windows and preserves their affine hull. The latter file also contains the spectral-gap theorem from the first version.
- [BoundaryLiteral.lean](../formal/Anderson/BoundaryLiteral.lean) states `matrix_boundary_literal` with the supremum of the normalized residual root limsups, the original matrix eigenvalue equations and cosine moments. [BoundaryTheorem.lean](../formal/Anderson/BoundaryTheorem.lean) proves `matrix_boundary_uniform`, `matrix_boundary_attains`, and the strict and equality alternatives for the supremum.
- [GeneralFourier.lean](../formal/Anderson/GeneralFourier.lean), [GeneralStorage.lean](../formal/Anderson/GeneralStorage.lean) and [GeneralEnergy.lean](../formal/Anderson/GeneralEnergy.lean) build the certificate and its energy estimates. [BoundaryCeiling.lean](../formal/Anderson/BoundaryCeiling.lean) gives the common ceiling.
- [GeneralGram.lean](../formal/Anderson/GeneralGram.lean) and [GeneralLimit.lean](../formal/Anderson/GeneralLimit.lean) give Gram independence and the full-rank limit of the span. [BoundaryRigidity.lean](../formal/Anderson/BoundaryRigidity.lean) extracts exact edges from a finite segment, [BoundaryFinite.lean](../formal/Anderson/BoundaryFinite.lean) establishes the stationary orbit, and [BoundaryFixedBlock.lean](../formal/Anderson/BoundaryFixedBlock.lean) proves `matrix_boundary_energy_block` at $N=m+d+3$. [BoundaryRate.lean](../formal/Anderson/BoundaryRate.lean) converts this bound into geometric and raw-residual estimates.
- [BoundarySpectralExtract.lean](../formal/Anderson/BoundarySpectralExtract.lean) obtains the weights from the restricted isometry. [BoundarySpectralRealize.lean](../formal/Anderson/BoundarySpectralRealize.lean) constructs the real orbit from the weights, and [BoundaryAttain.lean](../formal/Anderson/BoundaryAttain.lean) proves the startup and all-step projection identities.
- [BoundaryExampleCore.lean](../formal/Anderson/BoundaryExampleCore.lean), [BoundaryExample.lean](../formal/Anderson/BoundaryExample.lean), [BoundaryExampleScales.lean](../formal/Anderson/BoundaryExampleScales.lean) and [Boundary.lean](../formal/Anderson/Boundary.lean) verify the three-dimensional example, including its strict worst-case factor and seven-step energy block. The explicit four-dimensional certificate, its connection to AA(1), the fourth-root bound and the rational cycle are in [Certificate.lean](../formal/Anderson/Certificate.lean), [Iteration.lean](../formal/Anderson/Iteration.lean), [Asymptotic.lean](../formal/Anderson/Asymptotic.lean) and [FourCycle.lean](../formal/Anderson/FourCycle.lean). Proposition 4 uses a shorter quadratic estimate with the same loss constant.

The toolchain is Lean 4.36.0 with Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The axiom reports for the main results list `propext`, `Classical.choice` and `Quot.sound`. Build and inspection commands appear in the [repository README](../README.md).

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
