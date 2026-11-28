# 窗口 Anderson 加速的严格数值半径上界

**LVfa**

预印本 · 初稿 2026 年 11 月 27 日 · 修订于 2026 年 11 月 28 日

## 摘要

设 $W$ 为有限维实矩阵，$0<w=w(W)<1$ 为其复化的数值半径。对固定记忆长度 $m\ge1$ 的普通无阻尼 Anderson 加速，我们证明，所有实初始残差的最坏渐近根因子严格小于 $w$，当且仅当模为 $w$ 的特征值相位上不存在概率分布使前 $m$ 个余弦矩等于 $w,w^2,\ldots,w^m$。若该分布存在，一个实单位初值从启动起逐步满足 $r_k=W^k r_0$ 和 $\|r_k\|=w^k$。若该分布不存在，所有轨道都满足同一个几何上界和同一个原始残差块界 $\|r_{k+L}\|\le w^L\|r_k\|/2$。证明从一段能量损失趋于零的窗口提取 Gram 矩阵，利用仿射窗口的张成约束与满秩性质，提取出 $W/w$ 在其上保持内积的不变子空间。三维例子区分了数值域接触相位与特征值相位。在 Lerman 与 Zhang 的四维例子中，我们给出显式因子 $(18/25)(32/33)^{1/4}$。主判据、两个分支和例子的定量结论均有 Lean 4 证明。

## 1. 迭代与主结果

在欧氏空间 $\mathbb R^d$ 中工作，其中 $1\le d<\infty$。固定整数 $m\ge1$ 与初始残差 $r_0$。普通无阻尼迭代使用最近至多 $m+1$ 个残差，取其范数最小的仿射组合。

$$
I_k=\{\max(0,k-m),\ldots,k\},\qquad
y_k=P_{\operatorname{aff}\{r_j:j\in I_k\}}(0),\qquad r_{k+1}=Wy_k.
$$

其中 $P$ 是欧氏正交投影。因此 $y_0=r_0$，$r_1=Wr_0$。仿射系数之和为一，允许负值。即使最小化系数不唯一，投影向量也唯一。一旦出现零残差，下一次投影的仿射窗口包含零，故投影为零，以后各步依次延拓为零。对于仿射不动点映射 $x\mapsto Wx+b$，由于系数之和为一，对普通无阻尼 Anderson 更新取残差，恰好得到这一递推。在 $w(W)<1$ 下，由 $\rho(W)\le w(W)$ 知 $I-W$ 可逆，故每个实初始残差都可由某个初始迭代点取得。

记 $W_{\mathbb C}$ 为逐项复化矩阵，采用第一变量共轭线性的标准厄米内积。定义

$$
w(W)=\max_{\|z\|=1,\ z\in\mathbb C^d}|z^*W_{\mathbb C}z|,
\qquad \rho(W)=\max_{\lambda\in\sigma(W_{\mathbb C})}|\lambda|.
$$

对 $r_0\ne0$，令

$$
\mathcal R(W,m;r_0)=\limsup_{k\to\infty}
\left(\frac{\|r_k\|}{\|r_0\|}\right)^{1/k}.
$$

记 $\mathcal R_*(W,m)=\sup_{r_0\ne0}\mathcal R(W,m;r_0)$。有限步终止的轨道具有零根因子。

设 $0<w=w(W)<1$。模为 $w$ 的特征值在单位圆上的相位构成有限集合

$$
\Lambda=\{z\in\mathbb C: |z|=1,\; wz\in\sigma(W_{\mathbb C})\}.
$$

对每个不同相位 $z\in\Lambda$ 取一个变量 $p_z$，记下列线性可行性问题为 (M)。

$$
p_z\ge0,\qquad
\sum_{z\in\Lambda}p_z=1,\qquad
\sum_{z\in\Lambda}p_z\operatorname{Re}(z^j)=w^j
\quad(1\le j\le m).
$$

由于 $\operatorname{Re}(z^j)=\cos(j\arg z)$，这些条件给出余弦矩。若 $\Lambda$ 为空，总质量条件使 (M) 无解。

**定理 1（数值半径边界判据）。** 设 $0<w=w(W)<1$，固定 $m\ge1$。则

$$
\mathcal R_*(W,m)<w
\quad\Longleftrightarrow\quad
\text{矩方程 (M) 无解}.
$$

若 (M) 无解，存在仅依赖于 $(W,m)$ 的 $0<g<w$、$C\ge1$ 和整数 $L\ge1$，使每个实初始残差以及所有 $k\ge0$ 满足

$$
\|r_k\|\le Cg^k\|r_0\|,\qquad
\|r_{k+L}\|\le\tfrac12 w^L\|r_k\|,\qquad
\mathcal R_*(W,m)\le g.
$$

若 (M) 有解，则存在一个实单位初始残差 $v$，使 $r_k=W^kv$ 且 $\|r_k\|=w^k$ 对所有 $k\ge0$ 成立，因而上确界等于 $w$ 并在同一初值上取到。

**谱半径严格不等式的推论。** $\rho(W)<w<1$ 蕴含 $\Lambda=\varnothing$，从而恢复初稿中的统一严格上界。在严格分支，$\sup_{r_0\ne0}\|r_k\|/(w^k\|r_0\|)\le C(g/w)^k\to0$。仅知每条轨道有各自不同的严格因子，或仅知其残差除以 $w^k$ 后趋于零，均不足以得到定理中的严格上确界。

Anderson 针对非线性积分方程提出了这一混合方法 [1]。Walker 与 Ni [2] 说明全历史线性情形与 GMRES 的联系。Toth 与 Kelley [3] 研究压缩假设下有限记忆方法的收敛性。De Sterck、He 与 Krzysik [4] 给出线性滑动窗口的多项式递推。Garner、Lerman 与 Zhang [5] 研究对称情形。

在欧氏压缩情形，Lerman 与 Zhang [6，定理 4.1] 对基准 $q=\|W\|\in(0,1)$ 给出了特征值相位矩判据，从而得到原始残差的统一严格块界，或构造出逐步重现不动点迭代的轨道。当 $q=w$ 时，该判据与定理 1 一致。该文定理 5.1 给出数值半径上界，其残差估计也适用于混合系数受限的算法。定理 5.4 证明，若在数值域与半径 $w$ 圆周的所有接触点上无法配出所需的余弦矩，则普通轨道的根因子有公共严格上界。接触点集合包含 $\{wz:z\in\Lambda\}$，也可能含有其他点。

该文定理 S3.7 证明，若有一个不变子空间，其上 $W=wU$、$U$ 为正交算子，且 $U$ 的特征值相位满足矩方程，则能构造逐步重现不动点迭代的初值。定理 S3.10 刻画了达到上界的按比例周期轨道，并给出其中正交块的有限阶性质。注 S3.13 中的四维矩阵满足 $\rho(W)<w$ 且接触集上的矩方程有解，见第 5 节。下文的有限块论证适用于所有轨道。当统一严格间隔不存在时，论证给出一个实际的不变子空间，$W/w$ 在其上为正交算子。上述比较依据 v1。截至 2026 年 11 月 28 日，arXiv 提交记录仅列有该版本。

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

在 $(x,Ax/2)$ 上使用证书，再用 $S\preceq 2I$，便得中间的不等式。最后的恒等式来自第一条窗口关系取 $j=i$。由柯西–施瓦茨不等式还有 $\|u_{i+1}\|\le\|Au_i\|$。

利用 $u_0=r_0$ 和能量的单调性，对 $n\ge0$ 有

$$
\|r_{n+1}\|^2=w^{2(n+1)}\|Au_n\|^2
\le2w^{2(n+1)}E(u_0)
\le4w^{2(n+1)}\|r_0\|^2.
$$

因此每个 $k\ge0$ 均有 $\|r_k\|\le2w^k\|r_0\|$，故 $\mathcal R_*(W,m)\le w$。这个估计只用到 $w>0$ 与普通轨道的投影规则。

## 3. 有限窗口极限与外围谱

**引理 3（有限段等号与正交不变子空间）。** 若 (M) 无解，令 $p=d+1$、$N=m+p+2=m+d+3$。存在 $0<\eta<1$，使每个满足第 2 节两条窗口关系的序列均有

$$
E(u_{k+N})\le\eta E(u_k)\qquad(k\ge0).
$$

**证明。** 先考虑 $k=0$ 且 $E(u_0)=1$ 的序列。若不存在公共 $\eta$，可取一列这样的序列，以 $\nu$ 编号，使 $E(u_N^{(\nu)})\to1$。单调性迫使所有中间能量趋于一。由于 $E$ 是半正定的，首向量可能无界。每个后继向量却满足 $\|u_{j+1}^{(\nu)}\|^2\le2E(u_j^{(\nu)})\le2$。对 $u_1^{(\nu)},\ldots,u_N^{(\nu)}$ 同时抽取收敛子列，以 $e_j=\lim_\nu u_{j+1}^{(\nu)}$ 记极限。于是 $0\le j\le N-1=m+d+2$ 时均有 $E(e_j)=1$。内积连续，故平移后的投影正交关系传到极限。

对每对相邻极限向量，$K$ 的二次型为零。半正定矩阵的二次型为零的向量均在其核中。因此

$$
Ae_j=S e_{j+1},\qquad A^\top e_{j+1}=(2I-S)e_j
\qquad(0\le j\le m+p).
$$

将第一式与 $e_{j+1}$ 作内积，利用相邻投影正交关系得 $\langle e_{j+1},Se_{j+1}\rangle=\|e_{j+1}\|^2$。其能量等于一，故 $\|e_{j+1}\|=1$。此处单位范数的指标从 1 开始。

对每个 $0\le b<p$，取 $f_i=e_{b+i+1}$，$0\le i\le m$，记 $V=\operatorname{span}\{f_0,\ldots,f_m\}$。对 $0\le j\le i\le m$，两条核方程和窗口内积关系给出

$$
\begin{aligned}
\langle f_i,Sf_j\rangle
 &=\langle e_{b+i+1},Ae_{b+j}\rangle=w^{\,i-j},\\
\langle f_i,(2I-S)f_j\rangle
 &=\langle e_{b+i+2},Ae_{b+j+1}\rangle=w^{\,i-j}.
\end{aligned}
$$

用到的最大指标是 $b+m+2\le m+d+2=N-1$。两式相加，再利用对称性，对所有 $i,j$ 均有 $\langle f_i,f_j\rangle=w^{|i-j|}=\langle f_i,Sf_j\rangle$。这组 Gram 向量线性无关。的确，对 $i\ge1$，$f_i-wf_{i-1}$ 与全部在前的向量正交，平方范数为 $1-w^2>0$，而首向量的范数为一。第二个 Gram 恒等式给出 $P_V S|_V=I_V$。于是 $S$ 在 $V$ 上是单射，诸列 $Ae_{b+j}=Sf_j$ 线性无关。

现在将张成关系传到极限。若列 $a_0^{(\nu)},\ldots,a_m^{(\nu)}$ 收敛到线性无关的 $a_0,\ldots,a_m$，且属于相应张成空间的 $z^{(\nu)}$ 收敛到 $z$，则 $z$ 属于极限诸列的张成空间。否则，增广列组 $(a_0,\ldots,a_m,z)$ 线性无关，其 Gram 行列式为正，对充分大的 $\nu$ 仍为正，这与每个近似增广列组线性相关矛盾。这一论证无需估计系数。将结论用于平移后的窗口，其极限列为 $Ae_{b+j}$，得 $x=e_{b+m+1}\in S(V)$。又有 $x=f_m\in V$。取 $v\in V$ 使 $Sv=x$，投影到 $V$ 得 $v=x$，故 $Sx=x$。再用第一条核方程，得到 $e_{b+m+1}=Ae_{b+m}$。

取 $b=0$ 的 Gram 窗口，$m+1$ 个线性无关向量要求 $m+1\le d$，故 $m\ge d$ 时上述极限已经不可能存在。现设 $m<d$。令 $v=e_{m+1}$、$x_i=e_{m+1+i}$（$0\le i\le d$）。对偏移 $b=0,\ldots,d$ 应用上面的结论，得到

$$
Sx_i=x_i\quad(0\le i\le d),\qquad
Ax_i=x_{i+1}\quad(0\le i<d).
$$

因此 $x_i=A^iv$ 对 $0\le i\le d$ 成立。对每个 $0\le i<d$，在 $j=m+1+i$ 处应用第二条核方程，得 $A^\top A x_i=(2I-S)x_i=x_i$。取循环子空间

$$
V_c=\operatorname{span}\{v,Av,\ldots,A^{d-1}v\}.
$$

由维数可知，存在最小的 $t\le d$，使 $A^tv$ 属于之前各幂向量的张成空间。因 $\|v\|=1$，有 $t\ge1$。该张成空间包含 $v$ 且在 $A$ 下不变，故包含所有 $A^iv$，从而等于 $V_c$。算子 $A^\top A$ 固定 $V_c$ 的每个生成元，因此 $A|_{V_c}$ 保内积。有限维空间到自身的线性等距映射为满射，故此限制算子是正交算子。

由 $m<d<p$，可以取偏移 $b=m$。该窗口中下标为 $(j,0)$ 的 Gram 元给出

$$
\langle v,A^jv\rangle=\langle e_{m+1},e_{m+j+1}\rangle=w^j
\qquad(1\le j\le m).
$$

将 $V_c$ 复化，其上的限制算子 $U$ 为酉算子。$U$ 的每个特征值 $z$ 满足 $|z|=1$，且它的特征向量也是 $A_{\mathbb C}$ 的特征向量，故 $z\in\Lambda$。记各特征空间的正交投影为 $P_z$，取 $p_z=\|P_zv\|^2$，对 $\Lambda$ 中其余相位取零权重。由酉算子的谱分解，$\sum_z p_z=\|v\|^2=1$ 且

$$
\langle v,A^jv\rangle
=\operatorname{Re}\langle v,U^jv\rangle_{\mathbb C}
=\sum_z p_z\operatorname{Re}(z^j).
$$

于是这些权重给出了 (M) 的一个解，与假设矛盾。

于是初始能量为一的序列具有公共 $\eta$。对起始于 $k$ 且初始能量为正的尾段，将序列平移并除以 $\sqrt{E(u_k)}$。初始能量为零时，尾段能量由非负性和单调性恒为零。引理得证。

## 4. 统一残差估计与达到上界的初值

**矩方程无解。** 迭代引理 3 并利用相邻块端点之间的单调性，得 $E(u_n)\le\eta^{\lfloor n/N\rfloor}E(u_0)$。结合 $u_0=r_0$、$\|Au_n\|^2\le2E(u_n)$ 和 $E(u_0)\le2\|r_0\|^2$，得到

$$
\|r_{n+1}\|\le 2w^{n+1}\eta^{\lfloor n/N\rfloor/2}\|r_0\|,\qquad
d_*=\eta^{1/(2N)},\quad g=wd_*,\quad C=2d_*^{-N}.
$$

因为 $N\lfloor n/N\rfloor\ge n+1-N$，这给出 $\|r_k\|\le Cg^k\|r_0\|$，也包括 $k=0$。再取 $k$ 次方根即得公共渐近上界。

对原始残差的块估计，任取满足 $\eta^q<1/16$ 的整数 $q\ge1$，置 $L=Nq+1$。从任意 $k$ 开始应用能量估计，得到 $\|Au_{k+Nq}\|^2\le4\eta^q\|u_k\|^2$。开平方后乘上 $w^{k+Nq+1}$，即得上界 $w^L\|y_k\|/2\le w^L\|r_k\|/2$。最后一步用到 $r_k$ 属于当前仿射窗口。由此得到定理 1 的严格分支。

**矩方程有解。** 设 (M) 有解，$T=A_{\mathbb C}$。每个单位相位的特征空间在 $T$ 与 $T^*$ 下均不变。事实上，$w(T)=1$ 蕴含下列厄米矩阵半正定

$$
H_z=I-\tfrac12(\bar z T+zT^*)
$$

若 $Th=zh$ 且 $|z|=1$，则 $\langle h,H_zh\rangle_{\mathbb C}=0$，故 $H_zh=0$，推出 $T^*h=\bar z h$。若还有 $Tg=ug$，则 $u\langle h,g\rangle_{\mathbb C}=z\langle h,g\rangle_{\mathbb C}$。因此不同单位相位的特征空间正交。

由于 $W$ 是实矩阵，$\Lambda$ 在复共轭下封闭。用 $a_z=(p_z+p_{\bar z})/2$ 代替给定的权重 $p_z$。即使一对共轭相位原来仅有一侧权重为正，这一操作也保持总质量和全部余弦矩。对 $a_z>0$ 的每个相位取单位特征向量 $h_z$。非实共轭对选成 $h_{\bar z}=\bar h_z$，对 $z=\pm1$ 则取实特征向量。后一种选择可以通过取特征向量的非零实部或虚部得到。由于不同相位对应的向量正交，

$$
v=\sum_{a_z>0}\sqrt{a_z}\,h_z
$$

是实单位向量，其中实性来自共轭对称。写 $v_i=A^iv$，各特征向量的正交性给出对所有 $i,j\ge0$ 成立的恒等式

$$
\langle v_i,v_{i+j}\rangle
=\sum_z a_z\operatorname{Re}(z^j).
$$

特别地 $\|v_i\|=1$，且 $1\le j\le m$ 时右边为 $w^j$。令 $R_k=w^kv_k$。在每个窗口中，包括启动阶段的短窗口，每个 $t\in I_k$ 均满足

$$
\langle R_k,R_t\rangle
=w^{k+t}\langle v_t,v_k\rangle
=w^{k+t}w^{k-t}=w^{2k}=\|R_k\|^2.
$$

最新的 $R_k$ 本身属于该仿射窗口，又与每个方向 $R_t-R_k$ 正交，故为窗口的最小范数点。从 $r_0=v$ 出发归纳可得 $y_k=r_k=R_k$、$r_{k+1}=WR_k=R_{k+1}$，特别地 $r_1=Wv$。即使窗口中出现重复向量或列线性相关，该投影论证也成立。这条实轨道在每一步都有 $\|r_k\|=w^k$。结合第 2 节的普遍上界，其根因子等于 $\mathcal R_*(W,m)=w$，定理 1 得证。

## 5. 两个例子

**三维例子与两种相位的区别。** 取 $m=1$ 及

$$
W=[1/2]\oplus
\begin{pmatrix}-1/4&-1/2\\0&-1/4\end{pmatrix}.
$$

右下块在复单位向量 $(s,t)$ 上的 Rayleigh 商为 $-1/4-\bar s t/2$。由于 $\bar s t$ 遍历半径为 $1/2$ 的圆盘，此块的数值域是以 $-1/4$ 为圆心、半径为 $1/4$ 的闭圆盘。将单位向量按两个块分解，可见整个数值域为该圆盘与 $1/2$ 的凸包。大圆盘 $|z|\le1/2$ 严格凸，其中两相异点的非平凡凸组合都在内部，因此模为 $1/2$ 的数值域接触点恰是 $1/2,-1/2$。故 $w=1/2$。在相应接触相位 $+1,-1$ 上分别取质量 $3/4,1/4$，所得一阶余弦矩为 $1/2$。

上三角矩阵的特征值为 $1/2$ 和 $-1/4$，故 $\rho(W)=w$ 且 $\Lambda=\{1\}$。实际外围特征值上任何概率分布的一阶余弦矩只能是 $1$。定理 1 给出 $\mathcal R_*(W,1)<1/2$，引理 3 的归一化能量块长为 $N=7$。第三个坐标单位向量满足 $\|We_3\|^2=5/16>1/4$，故以算子范数为基准所得的阈值更大。这个例子的 $\eta$ 数值及最优根因子尚未由以上估计确定。

**四维例子。** 考虑 [6，注 S3.13] 中的矩阵与记忆长度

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

定理 1 针对精确算术、有限维实矩阵、固定欧氏内积和固定记忆长度下的无约束仿射最小二乘。它要求 $0<w(W)<1$，允许 $\|W\|\ge1$，不要求预先给出混合系数上界。比较的基准是 $w(W)$。根因子可能超过 $\rho(W)$，见 [6，例 5.3]。归一化能量的可用块长为 $N=m+d+3$，原始残差的块长可取 $L=Nq+1$，其中 $\eta^q<1/16$。固定证书后，紧致性保证存在 $\eta=\eta(W,m)\in(0,1)$。一般矩阵的最优因子以及如何从矩阵条目计算出严格间隔，还有待研究。阻尼、系数截断、非精确最小二乘和非线性更新均超出本定理的范围。

Lean 证明使用有限维实矩阵及其逐项复化。下列模块均在 `formal/Anderson/` 之中。可行分支的形式证明按相位的实部合并共轭权重，得到的实轨道与第 4 节的对称化构造具有相同的余弦矩。

- 实际递推、仿射投影、启动窗口及零延拓见 [GeneralRun.lean](../formal/Anderson/GeneralRun.lean) 和 [General.lean](../formal/Anderson/General.lean)。Lean 的自然数减法使短窗口用重复的 $r_0$ 补齐，所得仿射包与 $I_k$ 的一致。后一文件也包含初稿中的谱半径严格推论。
- 定理 `matrix_boundary_literal` 以归一化残差根因子的上极限的上确界、原矩阵的特征方程和余弦矩表述主判据。`matrix_boundary_uniform` 和 `matrix_boundary_attains` 分别给出严格分支和逐步等号，上确界的严格与取等分支也已形式化。[BoundaryLiteral.lean](../formal/Anderson/BoundaryLiteral.lean) · [BoundaryTheorem.lean](../formal/Anderson/BoundaryTheorem.lean)
- 傅里叶不等式、实 Ando 证书和能量估计分别见 [GeneralFourier.lean](../formal/Anderson/GeneralFourier.lean)、[GeneralStorage.lean](../formal/Anderson/GeneralStorage.lean) 和 [GeneralEnergy.lean](../formal/Anderson/GeneralEnergy.lean)。一般数值半径上界是 `matrix_boundary_ceiling`。[BoundaryCeiling.lean](../formal/Anderson/BoundaryCeiling.lean)
- Gram 线性无关性及张成关系在满秩极限下的传递见 [GeneralGram.lean](../formal/Anderson/GeneralGram.lean) 和 [GeneralLimit.lean](../formal/Anderson/GeneralLimit.lean)。[BoundaryRigidity.lean](../formal/Anderson/BoundaryRigidity.lean) 给出有限段上的逐步等号，[BoundaryFinite.lean](../formal/Anderson/BoundaryFinite.lean) 得到实轨道的平稳内积，[BoundaryFixedBlock.lean](../formal/Anderson/BoundaryFixedBlock.lean) 中的 `matrix_boundary_energy_block` 给出长度 $N=m+d+3$ 的能量收缩。[BoundaryRate.lean](../formal/Anderson/BoundaryRate.lean) 将其转为几何上界和原始残差的块界。
- `phaseMoments_of_orbitMoments` 从不变子空间上的等距限制提取权重，`orbitMoments_of_phaseMoments` 从权重构造实轨道。`orbitMoments_attain` 证明该轨道自启动起满足各步的仿射投影恒等式。[BoundarySpectralExtract.lean](../formal/Anderson/BoundarySpectralExtract.lean) · [BoundarySpectralRealize.lean](../formal/Anderson/BoundarySpectralRealize.lean) · [BoundaryAttain.lean](../formal/Anderson/BoundaryAttain.lean)
- 三维例子的接触点、矩条件、谱和范数比较、最坏因子严格小于 $1/2$ 及七步能量界见 [BoundaryExampleCore.lean](../formal/Anderson/BoundaryExampleCore.lean)、[BoundaryExample.lean](../formal/Anderson/BoundaryExample.lean)、[BoundaryExampleScales.lean](../formal/Anderson/BoundaryExampleScales.lean) 和 [Boundary.lean](../formal/Anderson/Boundary.lean)。四维例子的坐标证书、AA(1) 递推、四次方根上界和有理周期分别见 [Certificate.lean](../formal/Anderson/Certificate.lean)、[Iteration.lean](../formal/Anderson/Iteration.lean)、[Asymptotic.lean](../formal/Anderson/Asymptotic.lean) 和 [FourCycle.lean](../formal/Anderson/FourCycle.lean)。命题 4 的手证用了较短的二次型估计，所得损失常数相同。

工具链为 Lean 4.36.0，Mathlib 固定在提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。主要结果的公理查询只列出 `propext`、`Classical.choice` 和 `Quot.sound`。构建、公理检查与内核重放命令见[仓库说明](../README.md)。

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
