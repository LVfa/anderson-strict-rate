# 窗口 Anderson 加速的严格数值半径上界

**LVfa**

预印本 · 2026 年 11 月 27 日

## 摘要

对有限维实矩阵 $W$，考虑使用固定滑动窗口的普通 Anderson 加速。设 $w$ 为 $W$ 的复数数值半径。若谱半径严格小于 $w$ 且 $w<1$，则对每个固定记忆长度 $m\ge1$，所有初始残差的最坏渐近根因子严格小于 $w$。更具体地，存在统一块长 $L$，从任一轨道的任一指标起，经过 $L$ 步，欧氏残差范数至多为起始值的 $w^L/2$ 倍。证明用半正定能量刻画损失趋于零的窗口。极限窗口的 Gram 矩阵给出满列秩，由此可以把来自仿射窗口的张成约束传到极限，无须预设混合系数有界。该约束迫使一段极限轨道逐步执行未加速迭代，与 $W/w$ 某个幂的范数小于一矛盾。对 Lerman 与 Zhang 指出的四维矩阵，两步能量估计给出显式因子 $(18/25)(32/33)^{1/4}$。一般定理和显式估计均已在 Lean 4 中形式化。

## 1. 迭代与主结果

在欧氏空间 $\mathbb R^d$ 中工作，其中 $1\le d<\infty$。固定整数 $m\ge1$ 与初始残差 $r_0$。普通无阻尼迭代使用最近至多 $m+1$ 个残差，取其范数最小的仿射组合。

$$
I_k=\{\max(0,k-m),\ldots,k\},\qquad
y_k=P_{\operatorname{aff}\{r_j:j\in I_k\}}(0),\qquad r_{k+1}=Wy_k.
$$

其中 $P$ 是欧氏正交投影。因此 $y_0=r_0$，$r_1=Wr_0$。仿射系数之和为一，允许负值。即使最小化系数不唯一，投影向量也唯一。一旦出现零残差，下一次投影的仿射窗口包含零，故投影为零，以后各步依次延拓为零。对于仿射不动点映射 $x\mapsto Wx+b$，由于系数之和为一，对普通无阻尼 Anderson 更新取残差，恰好得到这一递推。

记 $W_{\mathbb C}$ 为逐项复化矩阵，采用第一变量共轭线性的标准 Hermite 内积。定义

$$
w(W)=\max_{\|z\|=1,\ z\in\mathbb C^d}|z^*W_{\mathbb C}z|,
\qquad \rho(W)=\max_{\lambda\in\sigma(W_{\mathbb C})}|\lambda|.
$$

对 $r_0\ne0$，令

$$
\mathcal R(W,m;r_0)=\limsup_{k\to\infty}
\left(\frac{\|r_k\|}{\|r_0\|}\right)^{1/k}.
$$

有限步终止的轨道具有零根因子。

**定理 1。** 设 $\rho(W)<w=w(W)<1$。对每个固定的 $m\ge1$，存在只依赖 $(W,m)$ 的 $0<g<w$、$C\ge1$ 和整数 $L\ge1$，使所有初始残差和所有 $k\ge0$ 均满足下面前两式。第三式是相应的渐近结论。

$$
\|r_k\|\le Cg^k\|r_0\|,\qquad
\|r_{k+L}\|\le \tfrac12 w^L\|r_k\|,\qquad
\sup_{r_0\ne0}\mathcal R(W,m;r_0)\le g<w.
$$

特别地，$\|r_k\|/(w^k\|r_0\|)$ 对所有非零 $r_0$ 一致趋于零。定理给出了所有初值共用的严格间隔。单有每个初值各自的严格不等式，仍容许这些根因子的上确界等于 $w$。

Anderson 最初针对非线性积分方程提出了这一混合方法 [1]。Walker 与 Ni [2] 研究固定点迭代的 Anderson 加速，并在全历史线性情形建立与 GMRES 的联系。Toth 与 Kelley [3] 研究压缩假设下有限记忆迭代的收敛性。De Sterck、He 与 Krzysik [4] 给出线性滑动窗口问题的多项式递推并分析残差模式。Garner、Lerman 与 Zhang [5] 处理对称情形。对于数值半径，Lerman 与 Zhang [6，定理 5.1] 给出普通轨道的上界 $w$，其残差估计也适用于系数受限的版本。该文定理 5.4 说明，若数值域接触角上不存在概率测度，使前 $m$ 个余弦矩分别为 $w^j$，则存在公共严格改进。定理 S3.10 表明，若按比例周期的轨道达到 $w$，必有 $\rho(W)=w$。注 S3.13 指出余下的情形为 $\rho(W)<w$ 且接触集矩方程有解，并给出本文第 5 节的例子。定理 1 对普通轨道也覆盖这一情形。上述比较依据 v1。截至 2026 年 11 月 27 日，arXiv 提交历史仅列有该版本。

## 2. 投影与能量

令 $A=W/w$、$u_k=w^{-k}y_k$，则 $r_{k+1}=w^{k+1}Au_k$。对当前窗口中的每个 $r_j$，投影满足 $\langle y_k,r_j-y_k\rangle=0$。在第 $i+1$ 步对 $r_{j+1}$ 应用此式，再取第 $b+m+1$ 步的仿射表示，得到两条窗口关系

$$
\begin{aligned}
\langle u_{i+1},Au_j\rangle
 &=w^{\,i-j}\|u_{i+1}\|^2
 &&(0\le j\le i,\ i-j\le m),\\
u_{b+m+1}&\in\operatorname{span}\{Au_b,\ldots,Au_{b+m}\}
 &&(b\ge0).
\end{aligned}
$$

第二式中的残差指标从 $b+1$ 到 $b+m+1$，取线性张成空间时可以消去非零的 $w$ 的幂。序列向前平移后，再将各项乘以同一实数，两条关系都保留。因此可以从任意指标起估计尾段，而无须重启算法。

**引理 2（能量证书）。** 存在实对称矩阵 $S$，使

$$
K=\begin{pmatrix}2I-S&-A^\top\\-A&S\end{pmatrix}\succeq0,\qquad
E(x)=\langle x,(2I-S)x\rangle.
$$

这是 Ando 数值半径判据的一种形式 [7, 8]。下证给出本证明使用的有限维构造。

对任意有限实向量列有

$$
Q_n(x_0,\ldots,x_n)
=2\sum_{j=0}^{n}\|x_j\|^2-2\sum_{j=0}^{n-1}\langle x_{j+1},Ax_j\rangle\ \ge0.
$$

为证非负性，令 $f(t)=\sum_{j=0}^n e^{ijt}x_j$。由 $w(A)=1$，逐点有 $\operatorname{Re}(e^{it}f^*Af)\le\|f\|^2$。在一周期上关于 $dt/(2\pi)$ 积分，左侧保留第 $j+1$ 项与第 $j$ 项的内积，右侧保留相同频率的内积。首尾之间没有交叉项。

固定 $x_0=x$，对其余向量最小化 $Q_n$。最小值具有 $\langle x,S_nx\rangle$ 的形式，初始 $S_0=2I$。归纳地，下一次最小化为

$$
\langle x,S_{n+1}x\rangle
=\min_y\left(2\|x\|^2-2\langle y,Ax\rangle+\langle y,S_ny\rangle\right).
$$

根据归纳假设和 $Q_{n+1}$ 的非负性，括号内对每个 $x,y$ 均非负。沿 $\ker S_n$ 改变 $y$ 得 $Ax\perp\ker S_n$，从而 $Ax\in\operatorname{ran}S_n$。取 $y=S_n^\dagger Ax$ 就能达到最小值，其中 $S_n^\dagger$ 在值域上是逆算子，在其正交补上为零。因此最小值能取到，且 $S_{n+1}=2I-A^\top S_n^\dagger A$ 实对称。给向量列末尾补零可知 $0\preceq S_{n+1}\preceq S_n\preceq2I$。有限维中，二次型逐点收敛，经极化得到极限矩阵 $S$。将最小值用任意固定 $y$ 处的值从上方估计并取极限，即得 $K\succeq0$。

特别地，对任意相邻的归一化混合残差，

$$
0\le E(x)\le2\|x\|^2,\qquad
\|Ax\|^2\le2E(x),\qquad
E(u_i)-E(u_{i+1})=
\left\langle (u_i,u_{i+1}),K(u_i,u_{i+1})\right\rangle.
$$

在 $(x,Ax/2)$ 上使用证书，再用 $S\preceq 2I$，便得中间的不等式。最后的恒等式来自第一条窗口关系取 $j=i$。由柯西–施瓦茨不等式还有 $\|u_{i+1}\|\le\|Au_i\|$。因为 $\rho(A)<1$，对复化应用 Gelfand 公式可得正整数 $p$ 满足 $\|A_{\mathbb C}^{\,p}\|<1$。限制到等距嵌入的实空间，仍有 $\|A^p\|<1$。

## 3. 有限步收缩与窗口极限

**引理 3。** 任取满足 $\|A^p\|<1$ 的正整数 $p$。令 $N=m+p+2$。存在同一个 $0<\eta<1$，使满足第 2 节两条窗口关系的每个序列均有

$$
E(u_{k+N})\le\eta E(u_k)\qquad(k\ge0),\qquad N=m+p+2.
$$


**证明。** 先把初始能量归一为一。若在指标零处不存在这样的公共 $\eta$，可取一列满足窗口关系的序列，以 $\nu$ 编号，使 $E(u_N^{(\nu)})\to1$。单调性迫使所有中间能量趋于一。由于 $E$ 是半正定的，首向量可能无界。每个后继向量却满足 $\|u_{j+1}^{(\nu)}\|^2\le2E(u_j^{(\nu)})\le2$。对从 $u_1^{(\nu)}$ 到 $u_N^{(\nu)}$ 的有限向量列同时抽取收敛子列，以 $e_j$ 记极限，从 $e_0=\lim_\nu u_1^{(\nu)}$ 开始编号。于是 $0\le j\le m+p+1$ 时均有 $E(e_j)=1$。内积连续，故投影正交关系传到极限。

在每一对相邻向量上，$K$ 的二次型为零。半正定矩阵的二次型为零的向量均在其核中。因此

$$
Ae_j=S e_{j+1},\qquad A^\top e_{j+1}=(2I-S)e_j
\qquad(0\le j\le m+p).
$$

将第一式与 $e_{j+1}$ 作内积得 $\langle e_{j+1},Se_{j+1}\rangle=\|e_{j+1}\|^2$。其能量等于一，故 $\|e_{j+1}\|=1$。由此得到单位范数的指标从 1 开始。

固定 $0\le b<p$。令 $f_i=e_{b+i+1}$，$0\le i\le m$，记 $V=\operatorname{span}\{f_0,\ldots,f_m\}$。对 $0\le j\le i\le m$，两条核方程和窗口内积关系给出

$$
\begin{aligned}
\langle f_i,Sf_j\rangle
 &=\langle e_{b+i+1},Ae_{b+j}\rangle=w^{\,i-j},\\
\langle f_i,(2I-S)f_j\rangle
 &=\langle e_{b+i+2},Ae_{b+j+1}\rangle=w^{\,i-j}.
\end{aligned}
$$

用到的最大指标是 $b+m+2\le m+p+1$。两式相加，再利用对称性，对所有 $i,j$ 均有 $\langle f_i,f_j\rangle=w^{|i-j|}=\langle f_i,Sf_j\rangle$。这组 Gram 向量线性无关。的确，对 $i\ge1$，$f_i-wf_{i-1}$ 与全部在前的向量正交，平方范数为 $1-w^2>0$，而首向量的范数为一。第二个 Gram 恒等式给出 $P_V S|_V=I_V$。于是 $S$ 在 $V$ 上是单射，诸列 $Ae_{b+j}=Sf_j$ 线性无关。

现在将张成关系传到极限。若列 $a_0^{(\nu)},\ldots,a_m^{(\nu)}$ 收敛到线性无关的 $a_0,\ldots,a_m$，且属于相应张成空间的 $z^{(\nu)}$ 收敛到 $z$，则 $z$ 属于极限诸列的张成空间。否则，增广列组 $(a_0,\ldots,a_m,z)$ 线性无关，其 Gram 行列式为正，对充分大的 $\nu$ 仍为正，这与每个近似增广列组线性相关矛盾。这一论证无需估计系数。将结论用于平移后的窗口，其极限列为 $Ae_{b+j}$，得 $x=e_{b+m+1}\in S(V)$。又有 $x=f_m\in V$。取 $v\in V$ 使 $Sv=x$，投影到 $V$ 得 $v=x$，故 $Sx=x$。再用第一条核方程，得到 $e_{b+m+1}=Ae_{b+m}$。

从 $b=0$ 到 $p-1$ 连用可得 $e_{m+p}=A^pe_m$。由于 $m\ge1$，两端的范数都是一，这与 $\|A^p\|<1$ 矛盾。故初始能量为一的轨道具有公共 $\eta$。对起始于 $k$ 且初始能量为正的尾段，将序列平移并除以 $\sqrt{E(u_k)}$ 即可。初始能量为零时由单调性直接得出不等式。引理 3 得证。

## 4. 恢复原始残差范数

迭代引理 3 并利用相邻块端点之间的单调性，得 $E(u_n)\le\eta^{\lfloor n/N\rfloor}E(u_0)$。结合 $u_0=r_0$、$\|Au_n\|^2\le2E(u_n)$ 和 $E(u_0)\le2\|r_0\|^2$，得到

$$
\|r_{n+1}\|\le 2w^{n+1}\eta^{\lfloor n/N\rfloor/2}\|r_0\|,\qquad
d_*=\eta^{1/(2N)},\quad g=wd_*,\quad C=2d_*^{-N}.
$$

因为 $N\lfloor n/N\rfloor\ge n+1-N$，这给出 $\|r_k\|\le Cg^k\|r_0\|$，也包括 $k=0$。再取 $k$ 次方根即得公共渐近上界。

对原始残差的块估计，任取满足 $\eta^q<1/16$ 的整数 $q\ge1$，置 $L=Nq+1$。从任意 $k$ 开始应用能量估计，得到 $\|Au_{k+Nq}\|^2\le4\eta^q\|u_k\|^2$。开平方后乘上 $w^{k+Nq+1}$，即得上界 $w^L\|y_k\|/2\le w^L\|r_k\|/2$。最后一步用到 $r_k$ 属于当前仿射窗口。定理 1 得证。

## 5. 四维例子的显式上界

考虑 [6，注 S3.13] 中的矩阵与记忆长度

$$
B=\begin{pmatrix}a&2a\\0&a\end{pmatrix},\qquad
W=B\oplus(-B),\qquad a=9/25,\qquad m=1.
$$

对复单位向量 $(s,t)$，矩阵 $B$ 的 Rayleigh 商为 $a+2a\bar s t$，其中 $\bar s t$ 遍历半径为 $1/2$ 的圆盘。因此 $w(B)=2a$，而直和的数值半径等于各分量数值半径的最大值，故 $w=18/25$。由特征值得 $\rho(W)=a$，由奇异值得 $\|W\|=a(1+\sqrt2)<7/8$。在两个接触角 $0,\pi$ 上分别取质量 $(1+w)/2,(1-w)/2$，可实现一阶余弦矩 $w$。

**命题 4。** 对这个 AA(1) 例子，可以给出如下显式公共上界

$$
\sup_{r_0\ne0}\mathcal R(W,1;r_0)
\le \frac{18}{25}\left(\frac{32}{33}\right)^{1/4}
=0.714482352049\ldots<\frac{18}{25}.
$$

**证明。** 按 $(1,3,2,4)$ 重排四个坐标，将向量写成 $(x,z)\in\mathbb R^2\oplus\mathbb R^2$，令 $J=\operatorname{diag}(1,-1)$。此时 $A(x,z)=(J(x/2+z),Jz/2)$。在尚未终止的一步，写 $h=y_i$、$d=Wh-r_i$、$y_{i+1}=(1-t)Wh+t r_i$。投影给出 $\langle h,r_i\rangle=\|h\|^2$，再由实向量上的 Rayleigh 商界，

$$
-\langle h,d\rangle\ge(1-w)\|h\|^2,\qquad
|t|=\frac{|\langle Wh,d\rangle|}{\|d\|^2}
\le\frac{\|W\|}{1-w}\le\frac{25}{8}.
$$

当 $h\ne0$ 时，第一个不等式说明分母为正。当 $h=0$ 时，下一残差为零，递推随后延拓为零。

设 $u=(x,z)$、$v=(x',z')$，定义 $F(u)=\|x\|^2+3\|z\|^2$、$Lu=x-z$、$Mu=x-3z$。此证明中的 $L$ 表示线性映射。令

$$
D(u,v)=\|x'-Jx\|^2+2\|x'-Jz\|^2+\|z'-Jz\|^2.
$$

展开并使用 $\langle v,Au\rangle=\|v\|^2$，得 $F(u)-F(v)=D(u,v)$。对 $D$ 中的差使用加权柯西–施瓦茨不等式，得 $\|Lu\|^2,\|Lv\|^2\le(3/2)D(u,v)$。对相邻归一化三元组 $u=u_i,v=u_{i+1},s=u_{i+2}$，实际仿射更新与 $MA=JL/2$ 给出

$$
s=(1-t)Av+(t/w)Au,\qquad
Ms=\tfrac12(1-t)JLv+\tfrac{t}{2w}JLu.
$$

这里 $t$ 是在第 $i+2$ 步赋予较旧残差的系数。由上面的系数界，$(|1-t|+|t|/w)/2\le17/4$。因而 $\|Ms\|^2\le(867/32)D(u,v)$，同时 $\|Ls\|^2\le(3/2)D(v,s)$。将 $F$ 用两个差重写，并使用 $3ab\le18a^2+b^2/8$，得到

$$
\begin{aligned}
F(s)&=3\|Ls\|^2-3\langle Ls,Ms\rangle+\|Ms\|^2\\
&\le21\|Ls\|^2+\tfrac98\|Ms\|^2\\
&\le\tfrac{63}{2}D(v,s)+\tfrac{7803}{256}D(u,v)\\
&\le32\,[F(u)-F(s)].
\end{aligned}
$$

于是 $F(u_{i+2})\le(32/33)F(u_i)$。按每两步迭代此式，注意 $F$ 是范数的平方且 $r_{k+1}=w^{k+1}Au_k$，即得命题 4 中的四次方根。例如，由 $A$ 的上述表达式配方可得 $\|Au\|^2\le(2/3)F(u)$。小数仅供对照，不等式本身只使用精确常数。

有一条轨道可直接用有理数计算。在原坐标中取 $r_0=(1,0,1,0)$，用 $t_j$ 表示 $y_j$ 中 $r_{j-1}$ 的系数。代入 $t_j=\langle r_j,r_j-r_{j-1}\rangle/\|r_j-r_{j-1}\|^2$ 得

$$
(t_1,t_2,t_3,t_4)=
\left(\frac{81}{706},0,-\frac{81}{544},0\right),\qquad
r_4=c r_0,\quad r_5=c r_1,\quad c=\frac{6561}{441250}.
$$

两个窗口端点同乘一个非零标量时投影也乘以该标量，因此每过四步，残差对重复并乘以 $c$。其根因子 $c^{1/4}=0.3491976640\ldots$ 属于这个具体初值。命题 4 的上界适用于一切初值，精确的最坏根因子仍未求出。

## 6. 适用范围与形式验证

这些结论针对精确算术、有限维实矩阵和欧氏范数下的无约束仿射最小二乘。记忆长度 $m$ 预先固定，$g$ 和 $L$ 均可依赖于 $W,m$。一般证明通过紧致性保证其存在。它允许 $\|W\|\ge1$，对混合系数不设上界。比较的基准是 $w(W)$。根因子可能超过 $\rho(W)$，见 [6，例 5.3]。阻尼、系数截断、非精确最小二乘、非线性映射以及边界 $\rho(W)=w(W)$ 均需另行分析。

配套 Lean 源码用到仿射子空间的正交投影来定义实际迭代，并分别给出启动期索引和零残差吸收性的定理。一般定理采用逐项复化后的数值半径，以及 Mathlib 中复矩阵的谱半径。以下 Lean 文件均在 `formal/Anderson/` 目录中。

- 实际迭代、恢复原始残差和停止约定位于 [GeneralRun.lean](../formal/Anderson/GeneralRun.lean)。定理 1 的完整陈述 `matrix_AA_uniform`、统一严格上界 `matrix_AA_strict`、欧氏残差块界 `matrix_AA_residual_block`、`window_indices` 和 `rootFactor_of_zero` 位于 [General.lean](../formal/Anderson/General.lean)。
- 傅里叶不等式、实 Ando 证书和收缩幂分别位于 [GeneralFourier.lean](../formal/Anderson/GeneralFourier.lean)、[GeneralStorage.lean](../formal/Anderson/GeneralStorage.lean) 和 [GeneralSpectrum.lean](../formal/Anderson/GeneralSpectrum.lean)。
- 能量、Gram 矩阵、满秩窗口极限、有限段刚性、统一能量收缩及根因子估计分别位于 [GeneralEnergy.lean](../formal/Anderson/GeneralEnergy.lean)、[GeneralGram.lean](../formal/Anderson/GeneralGram.lean)、[GeneralLimit.lean](../formal/Anderson/GeneralLimit.lean)、[GeneralRigidity.lean](../formal/Anderson/GeneralRigidity.lean)、[GeneralCompact.lean](../formal/Anderson/GeneralCompact.lean) 和 [GeneralRate.lean](../formal/Anderson/GeneralRate.lean)。
- 四维坐标证书、与 AA(1) 的对应及精确的四次方根上界分别位于 [Certificate.lean](../formal/Anderson/Certificate.lean)、[Iteration.lean](../formal/Anderson/Iteration.lean) 和 [Asymptotic.lean](../formal/Anderson/Asymptotic.lean)。有理数周期轨道见 [FourCycle.lean](../formal/Anderson/FourCycle.lean)。命题 4 的手证采用了较短的二次型估计，所得损失常数相同。

工具链为 Lean 4.36.0，Mathlib 固定在提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。一般主定理和四维估计的公理报告均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。构建和核验命令见[仓库说明](../README.md)。

## 参考文献

1. D. G. Anderson. Iterative Procedures for Nonlinear Integral Equations. *Journal of the ACM* 12 (1965), 547–560. [Publisher](https://doi.org/10.1145/321296.321305)
2. H. F. Walker and P. Ni. Anderson Acceleration for Fixed-Point Iterations. *SIAM Journal on Numerical Analysis* 49 (2011), 1715–1735. [Publisher](https://doi.org/10.1137/10078356X)
3. A. Toth and C. T. Kelley. Convergence Analysis for Anderson Acceleration. *SIAM Journal on Numerical Analysis* 53 (2015), 805–819. [Publisher](https://doi.org/10.1137/130919398)
4. H. De Sterck, Y. He and O. A. Krzysik. Anderson Acceleration as a Krylov Method with Application to Convergence Analysis. *Journal of Scientific Computing* 99 (2024), article 12. [Publisher](https://doi.org/10.1007/s10915-024-02464-x)
5. C. Garner, G. Lerman and T. Zhang. Improved Convergence Factor of Windowed Anderson Acceleration for Symmetric Fixed-Point Iterations. *SIAM Journal on Numerical Analysis* 64 (2026), 1891–1922. [Publisher](https://doi.org/10.1137/24M1643591) · [Author manuscript](https://arxiv.org/abs/2311.02490v3)
6. G. Lerman and T. Zhang. When Windowed Anderson Acceleration Converges Faster. arXiv:2610.30073v1 (2026). [Version record](https://arxiv.org/abs/2610.30073) · [Full text](https://arxiv.org/html/2610.30073v1)
7. T. Ando. Structure of operators with numerical radius one. *Acta Scientiarum Mathematicarum (Szeged)* 34 (1973), 11–15. [Journal archive](https://acta.bibl.u-szeged.hu/14381/)
8. R. Bhatia and T. Jain. The numerical radius and positivity of block matrices. *Linear Algebra and its Applications* 656 (2023), 463–482. [Publisher](https://doi.org/10.1016/j.laa.2022.10.009)

© 2026 LVfa。本文采用[知识共享署名 4.0 国际许可协议](https://creativecommons.org/licenses/by/4.0/)。
