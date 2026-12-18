# 双阶乘相邻的完全幂

**Perfect Powers Adjacent to Double Factorials**

Yukun Hu · 2026 年 12 月 18 日 · 第 20 稿（修订预稿）· 尚未同行评审

[Zenodo DOI 10.5281/zenodo.25380849](https://doi.org/10.5281/zenodo.25380849) · [主定理代码 5354fdc](https://github.com/MIHUKUAKU/double-factorial-powers/tree/5354fdcdd2bb865a033384e2256e09d1847a029c)

**摘要**
本文的三项主要贡献是奇双阶乘的分层计费、奇素数次幂的单位群论证，以及多阶乘方程 $F_d(x)+A=y^2$ 的一般有限性定理。在 Hotta [\[4\]](#ref4) 的两条谱高度估计及两项素数估计下，前两项论证给出 $|x!!-y^k|=1$ 在 $x\ge1$、$y,k\ge2$ 时的全部五组解，并证明 Ulas [\[1\]](#ref1) 列出的四个平方下标已经完备。Lean 4 在这四项假设下验证了该分类。这里 $F_d(x)$ 是从 $x$ 起每次减 $d$ 所得全部正整数的乘积。对每个固定的正整数 $d$ 和整数 $A$，本文给出 $x$ 的显式上界。正平方平移使用 Hotta 的命题 4.2。在 $A=a^2$、$1\le a\le H$ 的范围内，最大可解下标的增长阶为 $\log H/\log\log H$。

## 1　主要贡献与双阶乘的完整分类

对奇双阶乘，本文按素因子的奇倍数出现了多少次来分层计费。对奇素数次幂，我们利用模素数幂的单位群，把两种符号和两类双阶乘归结到同一不等式，进而完成定理 1 的分类。对一般多阶乘，我们证明，去掉整除步长的素因子后，普通阶乘的剩余部分整除相同项数的多阶乘。定理 2 据此给出正平方平移的上界。

双阶乘 $x!!$ 是从 $x$ 起每次减 $2$ 所得全部正整数的乘积。不同的幂表示分别计数。

**定理 1（主定理）。** 在第 2 节式 (1)、(2) 及第 3、4 节所引素数估计下，方程

$$
|x!!-y^k|=1,\qquad x\ge1,\quad y,k\ge2
$$

的整数解恰为下表列出的五个三元组 $(x,y,k)$。它们都满足 $x!!+1=y^k$。

| $x$ | $x!!$ | 相邻的完全幂 | $(y,k)$ |
|---|---|---|---|
| 3 | 3 | 4 | $(2,2)$ |
| 4 | 8 | 9 | $(3,2)$ |
| 5 | 15 | 16 | $(4,2)$ 和 $(2,4)$ |
| 6 | 48 | 49 | $(7,2)$ |

同一个数 $5!!+1=16$ 给出 $(5,4,2)$ 和 $(5,2,4)$。下界 $y\ge2$ 排除了 $2!!-1=1$ 的平凡表示。

### 1.1　双阶乘方程的已有结果

Ulas [\[1\]](#ref1) 定理 3.1 对 $y^2=x!!+A$ 的非平方平移用模素数的障碍证明有限性，对正平方平移则在 Hall 猜想下得到有限性。该文第 385 页表 3 在 $x\le50$ 内列出 $A=1$ 的四个下标。本文证明这四个下标给出了全部平方解。

Novaković [\[2\]](#ref2) 定理 1.7 在 $abc$ 猜想下蕴含每个固定 $k\ge2$ 时的有限性。本文给出对所有指数同时有效的排除论证。

**证明思路。** 若 $k$ 有奇素因子 $\ell$，则 $y^k=(y^{k/\ell})^\ell$。排除所有奇素数次幂后，$k$ 必为 $2$ 的幂，相邻的完全幂也就一定是平方。第 3 节证明 Ulas 的平方表完备，第 4 节统一排除奇素数指数。

### 1.2　三项贡献及其与已有工作的关系

**一、奇双阶乘的分层计费。** 若 $(2n-1)!!+1=y^2$，则 $y-1,y+1$ 是相差 $2$ 的奇数。Tariolle [\[3\]](#ref3) 引理 3 要求 $v-u=1$、$2\mid uv$ 且 $v_3(uv)\ge5$。本文改用 Hotta [\[4\]](#ref4) 允许差为 $2$ 的估计，并将普通阶乘中按 $p,2p,\ldots,jp$ 计费的办法改为按 $p,3p,\ldots,(2j-1)p$ 计费。第 $j$ 层的端点由 $n/j$ 变为 $(2n-1)/(2j-1)$。由此，权重上界的系数从约 $1.496$ 降至 $1.244$，低于所需的 $1.2489$，第 3 节据此得到 $n<10^8$。

**二、奇素数次幂的单位群论证。** 对 $y^k=x!!+\sigma$，其中 $k$ 为奇素数、$\sigma=\pm1$，取满足 $k\nmid p(p-1)$ 的奇素因子 $p\mid x!!$。此时模 $p^{v_p(x!!)}$ 的单位群上取 $k$ 次幂是可逆的，故 $p^{v_p(x!!)}\mid y-\sigma$。结合两类双阶乘共有的赋值下界，第 4 节用同一不等式处理两种符号与两种奇偶性。这里沿用乘法阶方法 [\[7\]](#ref7)[\[13\]](#ref13)，并将 Hotta [\[4\]](#ref4) 的立方论证用于两类乘积。

**三、多阶乘的一般有限性。** 令 $F_d(x)$ 为从 $x$ 起每次减 $d$ 所得全部正整数的乘积，记其项数为 $n$。第 6 节证明，去掉整除 $d$ 的素数后，$n!$ 的剩余部分整除 $F_d(x)$。这给出对所有剩余类统一的权重界。结合 Hotta [\[4\]](#ref4) 命题 4.2，本文得到正平方平移的显式截断，并构造一族解来证明最大下标的增长阶。非平方平移与零平移分别由二次非剩余和大素因子处理。

**前人的方法。** 谱高度估计源于 OpenAI 的工作 [\[14\]](#ref14)[\[15\]](#ref15)。Tariolle [\[3\]](#ref3) 和 Berish [\[16\]](#ref16) 分别给出了 $n!+1=m^2$ 的 Lean 证明。据 [\[3\]](#ref3)，Tariolle 选题并指出与 Beal 问题的联系，GPT-6.3 Astra 找到谱不等式的用法并完成形式化。对于 Krasniqi [\[13\]](#ref13) 的问题，Hotta [\[4\]](#ref4) 定理 1.2 证明当 $n\ge8$ 且 $m,k\ge2$ 时，$|n!-m^k|>n$。本文直接引用其命题 4.2 和 4.3。

**独立的附录结果。** 对两个普通阶乘的和与差，若将完全幂的条件放宽为每个素因子的重数至少为 $2$，会多出 $13!-10!$ 这一项。附录 B 证明了这一分类，并在 $m+1$ 为奇素数的条件下，求出使 $a n!+m!$ 成为幂满数或完全幂的最小正系数 $a$ 的对数主项。

## 2　证明所用的权重与高度估计

记 $\log$ 为自然对数，$v_p(D)$ 为素数 $p$ 在 $D$ 中的指数，$\theta(z)=\sum_{p\le z}\log p$。对表中的任意一行 $J$，定义

$$
W_J(D)=\sum_{p\mid D}J_{v_p(D)}\log p.
$$

下面两行取自 Hotta [\[4\]](#ref4) 第 4 节式 (9) 及引理 4.1。令 $J_0=0$，当 $m>10$ 时令 $J_m=J_{10}$。表内列出的是权重的 $1000$ 倍。

| 指数 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | $\ge10$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $1000E$ | 736 | 472 | 400 | 328 | 270 | 230 | 199 | 173 | 154 | 138 |
| $1000V$ | 829 | 657 | 536 | 415 | 323 | 266 | 226 | 197 | 174 | 157 |

**平衡因子估计** （Hotta [\[4\]](#ref4) 命题 4.2，式 (12)）。若 $B,C$ 为互素且不同的正整数，$P=BC$，$\max(B,C)\le3\sqrt P$，则

$$
0.069\log P<W_E(P)+\tfrac23\log|C-B|+20.\tag{1}
$$

**相邻高次幂估计** （Hotta [\[4\]](#ref4) 命题 4.3，式 (14)）。若 $F,C$ 是相邻正整数，$C=y^k$，$k\ge5$，则

$$
0.0946\log F<W_V(F)+20.\tag{2}
$$

原式中 $R_5(C)$ 为满足 $1\le v_p(C)<5$ 的素数之积。此处它是空积，故 $0.7\log R_5(C)=0$。附录 A 说明这两式的常数来源。

### 2.1　乘积大小与素数估计

令 $n$ 表示乘积项数，故 $x=2n-1$ 或 $2n$。以下用 $F$ 统一表示 $(2n-1)!!$ 和 $(2n)!!$。我们有

$$
n\big(\log(2n)-1\big)\le\log F\le n\log(n+1).\tag{3}
$$

确实，$\log t$ 在每个区间 $[2j-2,2j]$ 上的平均值不超过中点值 $\log(2j-1)$。相加可得 $\tfrac12\int_0^{2n}\log t\,dt\le\log((2n-1)!!)\le\log((2n)!!)$。两列因子的算术平均数分别为 $n$ 和 $n+1$，故几何平均数至多为 $n+1$。

对素数的对数和，使用 Rosser 与 Schoenfeld [\[5\]](#ref5) 第 71 页定理 9 式 (3.32) 和定理 10 中 $d=7481$ 的一列，

$$
\theta(z)<1.01624z\quad(z>0),\qquad
\theta(z)>0.98z\quad(z\ge7481).
$$

## 3　平方情形

### 3.1　减号与偶双阶乘

$x\ge5$ 时 $3\mid x!!$，于是 $x!!-1\equiv2\bmod3$ 不可能是平方。$x=1,2,3,4$ 的减号值分别为 $0,1,2,7$，也没有符合要求的解。

若 $F=(2n)!!=2^n n!$ 且 $F+1=y^2$，在 $n\ge10^5$ 时 $y$ 为奇数。依照普通阶乘的分解（Tariolle [\[3\]](#ref3) 第 1、3 节，Hotta [\[4\]](#ref4) 式 (1)），取 $B=(y-1)/2$、$C=(y+1)/2$。两因子相邻、互素，且较大者不超过 $3\sqrt{BC}$。$P=F/4$ 的素因子均不超过 $n$。由式 (1)，

$$
0.069\log F<0.736\cdot1.01624n+21.
$$

而式 (3) 给出 $\log F>11n$，矛盾。因此只需检查 $1\le n<10^5$。

### 3.2　奇双阶乘的分层计费

现在 $F=(2n-1)!!$，若 $F+1=y^2$，则 $y$ 为偶数，$B=y-1,C=y+1$ 为互素奇数。两数相差 2，$P=BC=F$，且 $C\le 3\sqrt F$。式 (1) 给出

$$
0.069\log F<W_E(F)+21.\tag{4}
$$

Hotta [\[4\]](#ref4) 第 5 节式 (15) 利用 $p,2p,\ldots,jp$ 在普通阶乘中出现的条件 $p\le n/j$ 逐层扣减权重。在这里令 $X=2n-1$。对奇素数 $p$，只要 $p\le X/(2j-1)$，就有 $p,3p,\ldots,(2j-1)p$ 这 $j$ 个因子，故 $v_p(F)\ge j$。因此，对 $J=E,V$ 两行权重均有

$$
W_J(F)\le J_1\theta(X)
-\sum_{j=2}^{10}(J_{j-1}-J_j)\theta\left(\frac X{2j-1}\right).
$$

每个奇素数先按 $J_1$ 计入。达到第 $j$ 层时扣去 $J_{j-1}-J_j$，所得权重仍不低于实际值。右边对素数 $2$ 多计了一个正权重，故不影响上界。在平方问题中取 $J=E$。当 $n\ge10^8$ 时，$X/19>7481$，从而

$$
\begin{aligned}
\frac{W_E(F)}X
&<1.01624 E_1-0.98\sum_{j=2}^{10}\frac{E_{j-1}-E_j}{2j-1}\\
&=\frac{807610004177}{1299065625000}<0.622.
\end{aligned}
$$

从而式 (4) 的右边小于 $1.244n+21$。左边由式 (3) 大于 $0.069\cdot18.1n=1.2489n$，矛盾。这里用到 $\log(2\cdot10^8)>19.1$。

### 3.3　剩余范围的整数核验

Hotta [\[4\]](#ref4) 第 8 节也以模素数的剩余类排除非幂。这里分别对两个公差为 $2$ 的乘积作递推。程序 `check-double-factorial-18.cpp` 依次乘入 $2n-1$ 或 $2n$，只保存模数下的余数。先列出模 $65536$ 的所有平方剩余，再使用奇素数 $p$。对 $z\equiv F+1\bmod p$，当 $z=0$ 或 $z^{(p-1)/2}\equiv1\bmod p$ 时保留。这样保留了所有平方候选。每个模数下的乘积从头递推，中间被排除的下标仍参与后续乘法。

| 乘积 | 初始候选数 | 模 $65536$ 后 | 从 $3\cdot10^8$ 以上开始所用素数个数 | 保留的下标 $n$ |
|---|---|---|---|---|
| $(2n)!!$ | 99,999 | 99,998 | 17 | 2，3 |
| $(2n-1)!!$ | 99,999,999 | 10,424,804 | 26 | 2，3 |

另一次计算从 $2\cdot10^8$ 以上开始，分别用了 17 和 23 个素数，得到相同的下标。这里的 $n$ 是项数，所以对应的 $x$ 分别是 $4,6$ 与 $3,5$。最后直接检验平方恒等式。程序用试除确认模数为素数，所有模乘在无符号 64 位整数范围内。

## 4　排除全部奇素数次幂

若指数有奇素因子，可以把其余部分吸收进底数。以下假定 $k$ 是奇素数且 $y^k=F+\sigma$，其中 $\sigma\in\{1,-1\}$。

### 4.1　单位群与两类双阶乘的共同下界

Erdős 与 Obláth [\[7\]](#ref7) 第 2 节用素因子的乘法阶限制幂和与幂差。Krasniqi [\[13\]](#ref13) 引理 3.2 对商 $(y^k-\sigma)/(y-\sigma)$ 给出了相应的素因子限制。这里将它写成素数幂的整除式，以保留 $F$ 中每个素因子的全部重数。

**关键整除关系。** 设奇素数 $p\mid F$。如果 $k\nmid p(p-1)$，那么

$$
p^{v_p(F)}\mid y-\sigma.\tag{5}
$$

事实上 $y^k\equiv\sigma^k\bmod p^e$，$e=v_p(F)$，而模 $p^e$ 的单位群阶为 $p^{e-1}(p-1)$，与 $k$ 互素。由欧拉定理，取 $k$ 次幂在该群上可逆，故式 (5) 成立。这一步同时处理正负两种情况。

在 $n$ 项公差为 2 的乘积中，因 $2$ 在模 $p$ 下可逆，每连续 $p$ 项恰有一个 $p$ 的倍数，故 $v_p(F)\ge\lfloor n/p\rfloor$。取任意一组满足 $p\le n$、$k\nmid p(p-1)$ 的奇素数。将式 (5) 相乘，取对数并用 $\lfloor n/p\rfloor\ge n/p-1$ 和式 (3)，得到

$$
\sum_p\left(\frac1p-\frac1n\right)\log p
\le\frac{\log(y-\sigma)}n
\le \frac{\log(n+1)}k+\frac{\log 3}n .\tag{6}
$$

最后一步来自 $y-\sigma\le (F+1)^{1/k}+1\le3(n+1)^{n/k}$。

### 4.2　立方与模三余二的素数

Hotta [\[4\]](#ref4) 第 7.4 节式 (22) 已利用模 $3$ 余 $2$ 的素数，将普通阶乘中的相应素数幂集中到一个线性因子。为兼顾奇双阶乘，我们去掉 $2$，只保留两类乘积共有的下界 $\lfloor n/p\rfloor$。取 $k=3$，记

$$
\Theta(t)=\sum_{\substack{5\le p\le t\\p\equiv2\pmod3}}\log p,\qquad
I(n)=\int_5^n\frac{\Theta(t)}{t^2}\,dt.
$$

逐项积分可得 $I(n)=\sum_{5\le p\le n,\ p\equiv2\bmod3}(1/p-1/n)\log p$，恰为式 (6) 对这组素数的左端。

**立方的统一截断。** Ramaré 与 Rumely [\[6\]](#ref6) 第 398 页定理 1 后的数值及定理 2 给出

$$
\left|\theta(t;3,2)-t/2\right|\le
\begin{cases}
2.072\sqrt t,&10^4\le t\le10^{10},\\
0.004560\,t/2,&t\ge10^{10}.
\end{cases}
$$

标准的 $\theta(t;3,2)$ 包含素数 $2$。扣去 $\log 2$ 后，两段都给出 $\Theta(t)>0.47t$。
前 616 枚符合要求的素数给出 $I(10^4)>3.17$。有理数核验见第 5 节。因此对 $n\ge10^4$，

$$
I(n)>3.17+0.47\log(n/10^4)>
\frac{\log(n+1)}3+\frac{\log3}n .
$$

第二个大于号在 $10^4$ 时成立，中间一项的导数 $0.47/n$ 大于右边的导数。与式 (6) 矛盾。

### 4.3　奇素数 $k\ge5$

若 $n\ge10^8$，则 $F$ 的素因子都不超过 $2n$，故式 (2) 右边至多为

$$
0.829\cdot 1.01624\cdot 2n+20.
$$

左边由式 (3) 大于 $0.0946\cdot18.1n$，矛盾。

若 $10^4\le n<10^8$，在式 (6) 中只取 $3\le p\le2000$ 且 $p\not\equiv0,1\bmod k$ 的素数。因 $1/n\le1/10^4$，只需用有理数逐项核对下界

$$
\sum_{\substack{3\le p\le2000\\ p\not\equiv0,1\pmod k}}
\left(\frac1p-\frac1{10000}\right)\log p>4 .
$$

对 $k>2000$，所有表内素数都符合条件，只需检查一次。计算所得的有理下界在 $k=5$ 时最小。式 (6) 右边却至多为 $\log(10^8)/5+(\log3)/10^4<3.685$。

### 4.4　$1\le n<10^4$ 的核验

对 $k\ge41$，素数 3 满足式 (5)。当 $n\ge3$ 时，

$$
y\ge3^{\lfloor n/3\rfloor}-1\ge2^{\lfloor n/3\rfloor}.
$$

对 $3\le n<10^4$，程序以整数位数核对 $F+1<2^{41\lfloor n/3\rfloor}$。当 $n=1,2$ 时 $F+1\le9<2^{41}$。

余下 $3\le k<41$ 的奇素数次幂，用式 (5) 构造

$$
T_k=\prod_{\substack{3\le p\le2000\\p\not\equiv0,1\pmod k}}
p^{v_p(F)} .
$$

由 $T_k\mid y-\sigma$ 得 $y\ge T_k-1$。若仅看二进制位数已能断定 $(T_k-1)^k>F+1$，直接排除。否则对 $F+1$ 和 $F-1$ 求整数 $k$ 次根后回代。偶双阶乘有 199 对 $(n,k)$ 需要回代，奇双阶乘有 15 对，没有解。

回到原方程，指数只能是 $2$ 的幂。第 3 节已确定相邻的平方只有 $4,9,16,49$，其中只有 $16$ 还能写成四次幂。主定理得证。 □

**推论（允许距离为零）。** 由 Bertrand 定理，$n\ge2$ 时在 $(n,2n)$ 中有奇素数，恰好一次整除 $(2n-1)!!$。对 $n\ge4$，在 $(n/2,n]$ 中有奇素数恰好一次整除 $2^n n!$。直接检查较小下标，$x!!=y^k$ 仅有 $4!!=2^3$。因此把题目改为距离至多 1，恰好多一组解。

## 5　形式化范围与计算复核

### 5.1　Lean 4 验证的命题

第 18 稿 [\[17\]](#ref17) 所附代码的主定理为
[`DoubleFactorial.classification_relative`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/Classification.lean)。其结论 [`Classification`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/Core.lean) 对所有 $x\ge1$、$y,k\ge2$ 给出方程与五个三元组之间的等价关系。下表四项是该定理的显式前提。本工程证明了从它们到结论的推导，四项估计本身仍由外部文献提供。

| Lean 中的前提 | 对应的数学结果 |
|---|---|
| [`Layers.RS`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/OddLayers.lean) | Rosser 与 Schoenfeld [\[5\]](#ref5)，定理 9、10 |
| [`RR`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/Progression.lean) | Ramaré 与 Rumely [\[6\]](#ref6)，两段误差界的下侧 |
| [`SquareSpectral (Hotta.W Hotta.E)`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/Height.lean) | Hotta [\[4\]](#ref4)，命题 4.2 的特例，见式 (1) |
| [`PowerSpectral (Hotta.W Hotta.V)`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/Height.lean) | Hotta [\[4\]](#ref4)，命题 4.3 的特例，见式 (2) |

有限检验在 Lean 内单独完成。$x\le256$ 的部分由内核归约验证，扩展到 $x\le19998$ 的部分也无需上述四项估计。对于更大的奇双阶乘，[`OddWalk`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/OddWalk.lean) 计算余数直至 $n=99\,999\,999$，筛选的正确性由 [`WalkProof`](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/lean/DoubleFactorial/WalkProof.lean) 证明。立方情形可在整数点使用

$$
I(n+1)-I(n)=\Theta(n)\left(\frac1n-\frac1{n+1}\right)\ge\frac{0.47}{n+1}\quad(n\ge10^4).
$$

因此形式化只需整数点上的素数估计。正文的距离为零推论和附录 B 均在主定理的验证范围之外。

提交 `5354fdc` 的[公理审计记录](https://github.com/MIHUKUAKU/double-factorial-powers/blob/5354fdcdd2bb865a033384e2256e09d1847a029c/checks/lean-audit.txt)列出 三项标准公理和 14 项由 `native_decide` 生成的依赖，未出现 `sorryAx`。这些有限计算还依赖本机编译执行的正确性。使用 Lean 4.36.0 时，可在仓库的 `lean` 目录依次执行

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

### 5.2　独立的整数与有理数检验

在仓库根目录用 Python 3.9 或更新版本和 C++17 编译器运行下列命令。须启用 Python 断言。两次 C++ 运行使用不同的素数序列。Lean 不读取这些程序的输出。

```sh
python3 check-prime-cube-18.py
clang++ -O3 -std=c++17 check-double-factorial-18.cpp -o /tmp/double18
/tmp/double18
/tmp/double18 200000000
```

沿用 Hotta [\[4\]](#ref4) 第 7.4 节的整数对数技巧，Python 脚本在求和处以有理数 $\frac{69}{3200}\lfloor\log_2(p^{32})\rfloor$ 代替 $\log p$，这是下界，因为 $\log2>0.69$。整数二进制位数给出精确的下取整。立方积分起点所得下界大于 $3.2266$，第 4.3 节的统一下界大于 $4.1726$。打印时的小数舍入不参与断言。程序还核对附录 A 中有限个局部不等式和附录 B 的候选。

### 5.3　作者贡献与工具说明

Yukun Hu 提出将普通阶乘的谱高度方法用于双阶乘，并将问题推广到任意固定步长和整数平移。本文的贡献详见第 1.2 节。数学推导、文献核对、程序与写作均有 ChatGPT 和 Codex 协助。第 6 节仅 $d=2$ 且 $A$ 非平方的情形另有 Lean 验证。

## 6　固定步长阶乘的平方平移

固定正整数 $d$。将 $x\ge1$ 唯一地写成 $x=r+(n-1)d$，其中 $1\le r\le d$，故 $n=\lceil x/d\rceil$。定义

$$
F_d(x)=\prod_{j=0}^{n-1}(r+jd).
$$

于是 $F_1(x)=x!$，$F_2(x)=x!!$。以下允许 $x$ 遍历全部正整数，不要求 $r$ 与 $d$ 互素。对 $H\ge1$，令

$$
M_d(H)=\max\bigl(\{x\ge1:\exists\,a,y\in\mathbb Z,\ 1\le a\le H,\ F_d(x)+a^2=y^2\}\cup\{0\}\bigr).
$$

**定理 2（固定平移的有限性与最大下标）。**
固定 $d\ge1$ 和 $A\in\mathbb Z$。当 $A$ 为正平方数时假设 Hotta [\[4\]](#ref4) 命题 4.2 的估计成立。则方程

$$
F_d(x)+A=y^2,\qquad x\in\mathbb Z_{\ge1},\quad y\in\mathbb Z                     \tag{7}
$$

只有有限多解。若 $A$ 不是平方数，则 $x<4d^2|A|$。若 $A=0$，则 $x<d\max\{4,2d\}$。若 $A=a^2$ 且 $a\ge1$，则有第 6.2 节式 (11) 的显式界，且 $x$ 充分大时 $F_d(x)<a^{10}$，这里起点只依赖于 $d$。对固定的 $d$，当 $H\to\infty$ 时，

$$
(d+o(1))\frac{\log H}{\log\log H}
 \le M_d(H)\le
 \left(\frac{2000d}{207}+o(1)\right)\frac{\log H}{\log\log H}.                   \tag{8}
$$

Ulas [\[1\]](#ref1) 定理 3.1 处理了 $d=2$ 的情形，Hotta [\[4\]](#ref4) 定理 1.6 给出 $d=1$ 的正平方平移界。本文利用的整除关系对任意步长都成立。去掉整除步长的素数后，$n!$ 余下的部分一定整除 $F_d(x)$。

### 6.1　非平方平移

沿用 Ulas 的非剩余方法。设 $p\nmid d$ 是奇素数且 $(A/p)=-1$，括号表示勒让德符号。若 $n\ge p$，前 $p$ 项遍历模 $p$ 的所有剩余类，故 $p\mid F_d(x)$。式 (7) 将推出 $y^2\equiv A\pmod p$，矛盾。因此 $n<p$，从而 $x<dp$。

为给出显式上界，写 $A=\varepsilon 2^e b c^2$，其中 $\varepsilon=\pm1$，$e=0,1$，$b$ 为奇正平方自由数。记 $d_0$ 为 $d$ 的奇数部分，$Q=4|A|d_0$。若 $b>1$，选素数 $q\mid b$，取 $m$ 模 $q$ 为非零二次非剩余，模其余奇素数 $p\mid Ad$ 均为 $1$，并令 $m\equiv1\pmod4$，当 $2\mid A$ 时加强为模 $8$ 余 $1$。这些模数的乘积整除 $Q$，中国剩余定理给出 $1\le m<Q$。二次互反律给出雅可比符号 $(A/m)=-1$。

若 $b=1$，平方自由核只能为 $-1,2,-2$。令 $m$ 模所有奇素数 $p\mid Ad$ 均为 $1$，对 $-1$ 取 $m\equiv3\pmod4$，对 $\pm2$ 取 $m\equiv5\pmod8$，同样得到 $(A/m)=-1$。故必有奇素数 $p\mid m$ 满足 $(A/p)=-1$，且 $p\nmid d$。于是 $x<4d d_0|A|\le4d^2|A|$。

当 $d=2$ 时，上界为 $8|A|$，奇下标还满足 $x<4|A|$。配套目录 `shifts/` 中的 Lean 定理 `nonsquare_bound` 和 `solutions_iff` 分别验证此特例的界及有限解表的完备性。

### 6.2　正平方平移与步长中的素因子

设 $A=a^2$，$a\ge1$，记 $F=F_d(x)$，可取 $y>0$。先假设 $F\ge a^2$。沿用 Hotta [\[4\]](#ref4) 第 6.1 节式 (18) 的处理，置

$$
g=\gcd(y-a,y+a),\qquad B=(y-a)/g,\qquad C=(y+a)/g.
$$

则 $B,C$ 是互素正整数，$BC=F/g^2$，$C-B=2a/g$。由于

$$
\frac{C}{\sqrt{BC}}=\frac{\sqrt{F+a^2}+a}{\sqrt F}\le1+\sqrt2<3,
$$

可以使用第 2 节式 (1)。表中 $E_0=0$，且 $E_{m-2}-E_m\le0.336$ 对所有 $m\ge2$ 成立。每次除去一个 $p^2$，权重增加至多 $0.336\log p$。故

$$
W_E(F/g^2)\le W_E(F)+0.336\log g.
$$

代入式 (1) 后，右侧 $\log g$ 的系数为 $2\cdot0.069+0.336-2/3<0$。舍去该项即得

$$
0.069\log F<W_E(F)+\frac23\log(2a)+20.                                    \tag{9}
$$

若 $F<a^2$，由 $0.069\log F<0.138\log a$ 可知式 (9) 仍成立。

**引理（任意步长的权重上界）。**
令 $\rho(d)=\sum_{p\mid d}(\log p)/(p-1)$。对所有 $1\le r\le d$，有

$$
W_E(F)\le0.736\,n\bigl(1.01624+\log d+\rho(d)\bigr).                       \tag{10}
$$

**证明。** 对 $p\nmid d$，任意连续 $p^k$ 项中恰有一项被 $p^k$ 整除。因此

$$
v_p(F)\ge\sum_{k\ge1}\left\lfloor\frac{n}{p^k}\right\rfloor=v_p(n!),
 \qquad T=\prod_{p\nmid d}p^{v_p(n!)}\mid F.
$$

由 $v_p(n!)\le n/(p-1)$，有 $\log T\ge\log(n!)-n\rho(d)$。逐项比较 $j+1\le r+jd\le d(j+1)$ 给出 $n!\le F\le d^n n!$，故 $\log(F/T)\le n(\log d+\rho(d))$。记 $\operatorname{rad}(F)$ 为不同素因子的乘积。$T$ 的素因子不超过 $n$，于是

$$
\log\operatorname{rad}(F)\le\theta(n)+\log(F/T).
$$

由 Rosser 与 Schoenfeld [\[5\]](#ref5) 定理 9 及 $E_m\le0.736$ 得式 (10)。 □

**显式截断。** 由 $\rho(d)\le\log d$，令 $K_d=0.736(1.017+2\log d)$。结合式 (9)、(10) 及 $\log F\ge\log(n!)\ge n(\log n-1)$，得到

$$
n(\log n-C_d)<L_a,\qquad
 C_d=1+\frac{K_d}{0.069},\qquad L_a=\frac{20+(2/3)\log(2a)}{0.069}.
$$

若 $n\ge\exp(C_d+1)$，则 $\log n-C_d\ge1$，故 $n<L_a$。两种情形合并为

$$
\boxed{x<d\max\{\exp(C_d+1),\,L_a\}.}                                    \tag{11}
$$

该界对步长的依赖至多为多项式阶。实际截断也可直接取满足 $n(\log n-C_d)<L_a$ 的最大正整数 $n$，再乘以 $d$。

### 6.3　幂上界与最大下标的增长阶

先给出一个与 $a$ 无关的起点。若 $n\ge\exp(2+3000K_d/7)$，则 $7n/3000>21$，且

$$
\left(0.069-\frac1{15}\right)\log F
 \ge\frac7{3000}n(\log n-1)>K_dn+21.
$$

从式 (9) 减去该下界，并用 $20+(2/3)\log2<21$，得到

$$
\frac1{15}\log F<\frac23\log a,\qquad F_d(x)<a^{10}.
$$

更一般地，取任意固定的 $s>2000/207$，则 $0.069-2/(3s)>0$。因 $\log F/n\to\infty$，同一论证给出 $F_d(x)<a^s$，起点只依赖于 $s,d$。

**式 (8) 的上界。** 记 $\lambda=2000/207$。对 $a\le H$，第 6.2 节给出 $n(\log n-C_d)<\lambda\log H+O(1)$。任取 $\delta>0$，置

$$
t=(\lambda+\delta)\frac{\log H}{\log\log H}.
$$

则 $t(\log t-C_d)=(\lambda+\delta+o(1))\log H$。因 $u(\log u-C_d)$ 最终严格递增，充分大的 $H$ 必有 $n<t$。由 $x\le dn$ 并令 $\delta\downarrow0$ 得到上界。

**下界构造。** 对 $n\ge4$，取 $x=dn$，则 $F_d(x)=d^n n!$ 是 $4$ 的倍数。置

$$
a_n=\frac{d^n n!}{4}-1,\qquad y_n=\frac{d^n n!}{4}+1.
$$

两数的平方差恰为 $F_d(dn)$。若 $a_n\le H<a_{n+1}$，则 $M_d(H)\ge dn$。由 $\log a_n\sim n\log n$ 和 $\log a_{n+1}/\log a_n\to1$，有 $\log H\sim n\log n$。故 $n\sim\log H/\log\log H$，这就证明了匹配的下界。式 (8) 确定了增长阶，两个常数之间仍有差距。

### 6.4　零平移

令 $h=\gcd(r,d)$，$b=r/h$，$D=d/h$。则 $F=h^n G$，其中 $G=\prod_{j=0}^{n-1}(b+jD)$ 且 $\gcd(b,D)=1$。假设 $n\ge\max\{4,2d\}$。若 $D=1$，则 $b=1$，$G=n!$。由 Bertrand 定理，在 $(n/2,n]$ 中有素数 $p$，它大于 $h$ 且在 $G$ 中只出现一次。

若 $D\ge2$，使用 Shorey 与 Tijdeman 的等差数列大素因子定理 [\[20\]](#ref20)。对互素的正整数 $b,D$，当 $D\ge2$ 且 $n\ge3$ 时，除 $(b,D,n)=(2,7,3)$ 外，$G$ 必有大于 $n$ 的素因子。此处 $n\ge4$，例外已排除。取这样的素数 $p$，它不整除 $D$，因此至多整除一项。又每项至多为 $nD\le n^2<p^2$，故 $v_p(G)=1$。因 $p>n\ge2h$，仍有 $v_p(F)=1$。两种情形都排除了平方，故 $x<d\max\{4,2d\}$。定理 2 得证。 □

### 6.5　与一般有限性判据的关系

对固定的 $d$，引理证明给出 $\log\operatorname{rad}(F)=O_d(n)$，而 $\log F\sim n\log n$。因此 $A\ne0$ 时，取多项式 $T^2-A$ 可与 Novaković [\[18\]](#ref18) 定理 1.6 在 $abc$ 假设下的判据对照。Stander [\[19\]](#ref19) 命题 2 在其两项高度假设之一成立时也给出一般的平方间距界。由其中的 $P(F)\le\operatorname{rad}(F)$，可得 $\log F\le15\log|A|+O_d(n)$。本文对 $A=a^2$ 使用 Hotta 的平衡因子估计，将 $\log a$ 的系数从该推论的 $30$ 降到 $2000/207$，并以式 (11) 显示步长的影响。

## 附录 A　两条谱高度估计的参数来源

这里说明 Hotta [\[4\]](#ref4) 如何得到式 (1)、(2) 中的常数，以及配套脚本核对了哪些有限不等式。下述参数选择、权重和局部估计均取自该文第 2 至 4 节。谱不等式本身见 OpenAI [\[14\]](#ref14)，另可对照 Tariolle [\[3\]](#ref3) 命题 2 对该输入的表述。

### A.1　两个因子的顺序

在本文的应用中 $B,C$ 互素，$|B-C|=1$ 或 $2$。记 $P=BC$，$H=\log\max(B,C)$。按 Hotta [\[4\]](#ref4) 第 3 节式 (5)，置

$$
a=\sqrt C+\sqrt B,\quad b=\sqrt C-\sqrt B,\quad z=a/b.
$$

则 $ab=C-B$，$z-1=2\sqrt B/b$，$z+1=2\sqrt C/b$。每个共轭将 $z$ 送到 $z$ 或 $z^{-1}$。由 $a\pm b$ 的表达式和互素性，在每个有限处都有 $\min(v_p(a),v_p(b))\le v_p(2)$。在 [\[4\]](#ref4) 定理 2.1 的记号中取 $b_p=2v_p(2)/3$、$A_*=H/3+10$，其中复嵌入的贡献上界为 $H/3+(5/3)\log2$。

若 $p\mid P$，则 $a,b$ 均为单位。令 $m=v_p(P)$，当 $p\mid B$ 时取 $i=0$，当 $p\mid C$ 时取 $i=1$。Hotta [\[4\]](#ref4) 第 3.2 节式 (6) 的局部估计以 $m/2$ 和 $m/2-1$ 分别作为 $z-(-1)^i$ 与 $D(z-(-1)^i)$ 的赋值下界，其中 $D$ 为该文定义的局部射流。这里采用 $q=13/4$，故 $r_0=q(3/4)^{1/4}$，$r_1=q(1/12)^{1/4}$。

### A.2　从局部估计到权重表

记 $G_i(m)$ 为素数 $p\ne3$ 的局部贡献系数，即它在素数求和中贡献 $G_i(m)\log p$。依 [\[4\]](#ref4) 式 (7)、(8)，取 $G_i(1)=-1/2$，$G_i(2)=0$。在 $3\le m\le10$ 时取

$$
d=m/2-1,\quad c=\min(m/2,(1+r_i)d/2),\qquad
G_i(m)=\frac{2(\sqrt{r_i d(2c-d)}-c)}{q-1}.
$$

当 $m>10$ 时，将 $m=10$ 的两个参数同时增加 $(m-10)/2$。由 $\sqrt{(u+h)(v+h)}\ge\sqrt{uv}+h$，每增加一阶，局部系数至少增加 $\lambda_i=(\sqrt{r_i}-1)/(q-1)$。对 $1\le m\le10$ 用有理下界检验、随后用斜率延拓，得到 [\[4\]](#ref4) 引理 4.1 式 (10)、(11) 的以下部分

$$
\begin{aligned}
(G_0(m)+G_1(m))/2&\ge 0.23567m-E_m,\\
G_0(m)&\ge0.328488m-V_m,\\
G_1(m)&\ge0.09949m\quad(m\ge5).
\end{aligned}
$$

按 [\[4\]](#ref4) 引理 4.1 的证明，脚本以 $r_i$ 的有理下界选择 $c$，再对根号取下界。这个 $c$ 仍然可用，且原式的选择使 $G_i$ 在允许区间内最大，故舍入方向正确。

### A.3　素数 2、3 与常数项

当 $3\mid P$ 且 $m\ge5$ 时，取 $c=d=(m-5)/2$，局部系数至少为 $(m-5)\lambda_i$。对 $1\le m\le4$ 取 $-3/2$。相对上述下界，扣去 $3\log3$ 即足够。若 $p\nmid P$，按 [\[4\]](#ref4) 第 3.3 节，当 $p>3$ 时由 $p\nmid C-B$ 可取零，$p=3$ 时取 $-3/2$，$p=2$ 时取 $-2$。

由 [\[4\]](#ref4) 式 (13)，除 $H/3$ 外的常数之和小于 $19$。对两个顺序取平均，并用 $H\le(\log P)/2+\log3$ 及 $0.23567-1/6>0.069$，得到式 (1) 在这里所需的界。对 $B=F,C=y^k$ 保留单一顺序，由 $H\le\log F+\log2$，$\log C\ge\log F-\log2$ 和 $0.328488+0.09949-1/3>0.0946$ 得式 (2)。

## 附录 B　两个普通阶乘的和与差

**已有的分类问题。** Erdős 与 Obláth [\[7\]](#ref7) 第 6 节定理 4 证明了两种符号下完全幂解的有限性，并在第 255 页列出候选等式。若允许下标相等，还包括 $2!+2!=4$。对 $n>m>1$ 的正号完全幂，KABATAN [\[8\]](#ref8) 给出了完整分类。Brindza 与 Erdős [\[9\]](#ref9) 定理 1 证明，固定项数的不同阶乘之和在最小下标充分大时不可能是幂满数。Pineda Montoya [\[10\]](#ref10) 定理 3.1 与命题 3.5 对更一般的带符号阶乘和给出了指数为一的素因子估计及显式门槛。

**本文的结论。** 称每个素因子的指数都至少为 $2$ 的正整数为幂满数。取 $n>m\ge2$ 和 $\sigma=\pm1$。下面证明，在所有 $n!+\sigma m!$ 中，恰有下表四项为幂满数。

| 幂满数 | 素因数分解 | 是否为完全幂 |
|---|---|---|
| $3!-2!=4$ | $2^2$ | 是 |
| $3!+2!=8$ | $2^3$ | 是 |
| $5!+4!=144$ | $2^4 3^2$ | 是 |
| $13!-10!=6\,223\,392\,000$ | $2^8 3^4 5^3 7^4$ | 否 |

最后一行的素因子指数最大公因数为 $1$，故它是放宽到幂满数后多出的一例。正号从 $m=5$ 起、负号从 $m=11$ 起再无幂满数，两个界均不能降低。本附录不依赖谱高度估计。

### B.1　两种符号的共同截断

沿用 Erdős 与 Obláth [\[7\]](#ref7) 第 254 至 255 页式 (16) 至 (18) 中对一次素因子的考察。令 $Q=n!/m!$，令 $q$ 为大于 $m/2$ 的最小素数，由 Bertrand 定理有 $q\le m$。写

$$
S=\prod_{m/2<p\le m}p.
$$

区间内的每个素数在 $m!$ 中恰出现一次。若 $m!(Q+\sigma)$ 幂满，就必须有 $S\mid Q+\sigma$。一旦 $n\ge2q$，$Q$ 中便有因子 $2q$，使 $q\nmid Q+\sigma$。故必有 $m<n<2q$。

下面证明 $m\ge6000$ 时不可能。写 $x=m/2,\ L=\log x>8$。由 Dusart [\[11\]](#ref11) 定理 6.9 式 (6.5)，将上界系数 $1.2762$ 放宽为 $1.28$，当 $z\ge3000$ 时

$$
\frac z{\log z}\left(1+\frac1{\log z}\right)\le\pi(z)
\le\frac z{\log z}\left(1+\frac{1.28}{\log z}\right).
$$

取 $y=x(1+0.35/L)$。由于 $\log y\le L+0.35/L$，令 $u=1/L\le1/8$，有

$$
\frac Lx\pi(y)\ge
\frac{(1+0.35u)(1+u+0.35u^2)}{(1+0.35u^2)^2}
>1+1.28u\ge\frac Lx\pi(x).
$$

中间不等式清分母后所得差为 $u(0.07-0.7735u^2-0.1225u^3-0.1568u^4)>0$。故 $q\le y$，$n-m<0.35m/L$，且 $\log n<L+1$。从而

$$
\log(Q+1)\le\log2+(n-m)\log n<0.394m.
$$

另一方面 $\pi(2x)>2x/L$，因为 $L(1-\log2)>(\log2)^2$。所以

$$
\log S\ge L(\pi(2x)-\pi(x))>0.84x=0.42m.
$$

这与 $S\mid Q+\sigma$ 矛盾。

### B.2　最后的七个候选

对 $2\le m<6000$，程序用 $Q\bmod S$ 的递推检验 $m<n<2q$，两种符号合计 117\,318 个三元组。只剩表中四个和下列三个。

$$
8!-6!=39600,\quad 9!+6!=363600,\quad 12!+10!=482630400.
$$

这三个数分别恰被 $11,101,19$ 整除一次。表中四个数直接分解，分类得证。

### B.3　使阶乘和成为幂满数或完全幂的最小系数

Broughan [\[12\]](#ref12) 定理 1 求出了 $m!$ 的平方自由部分的对数主项，其引理 1 和第 5 节按 $v_p(m!)=j$ 分层。这里对第 $j$ 层赋予补成 $k$ 次幂所缺的指数 $(-j)\bmod k$，再比较不同 $k$ 给出的最小系数。

设 $r=m+1$ 为奇素数，$n>m$ 可变。使 $a n!+m!$ 分别为幂满数和完全幂的最小正整数 $a$ 记为 $A_{\rm full}(m)$ 和 $A_{\rm pow}(m)$。当 $m\to\infty$ 时，

$$
\begin{aligned}
\log A_{\rm full}(m)&=(1/2+o(1))m,\\
\log A_{\rm pow}(m)&=
\begin{cases}
(\log2+o(1))m,&r\equiv1\pmod4,\\
(\tfrac12\log3+\tfrac{\pi}{2\sqrt3}+o(1))m,&r\equiv3\pmod4.
\end{cases}
\end{aligned}
$$

**证明。** 幂满仍要求 $S\mid aQ+1$，因此仍有 $n<2q$。对充分大的 $m$，Dusart [\[11\]](#ref11) 命题 6.8 给出 $2q\le m(1+1/(25\log^2(m/2)))$，故一致地有 $\log Q=O(m/\log m)=o(m)$。由素数定理 $\log S\sim m/2$，结合 $a\ge(S-1)/Q$ 得到下界。

取 $n=r$，则 $Q=r$。令 $1\le u,t<r$ 分别代表 $S^{-1}$ 和 $u^{-1}$ 模 $r$ 的剩余类。$S t^2u^3\equiv1\bmod r$，令 $a=(S t^2u^3-1)/r$。因 $p\le m/2$ 时 $v_p(m!)\ge2$， $m!S$ 已是幂满数，所得 $a n!+m!=m!St^2u^3$ 也幂满，且 $\log a\le\log S+4\log r$。这给出第一个上界。

令 $K_k=\prod_{p\le m}p^{(-v_p(m!))\bmod k}$，余数取 $0,\ldots,k-1$。逐一比较素因子的指数，$a n!+m!$ 为 $k$ 次幂的充要条件是存在正整数 $t$ 使  $aQ+1=K_k t^k$，所以 $a\ge (K_k-1)/Q$。对固定 $k$，有

$$
\log K_k=(c_k+o(1))m,\qquad
c_k=\sum_{j=1}^{\infty}\frac{(-j)\bmod k}{j(j+1)}.
$$

事实上固定 $J$，对 $1\le j\le J$，充分大的 $m$ 上区间 $(m/(j+1),m/j]$ 中的素数在 $m!$ 中恰出现 $j$ 次。逐段用素数定理，余项至多为 $(k-1)\theta(m/(J+1))$，再令 $J$ 趋于无穷。特别地 $c_2=\log2$，与 [\[12\]](#ref12) 定理 1 一致。从 $1/(j(j+1))=\int_0^1 x^{j-1}(1-x)\,dx$ 得

$$
c_3=\int_0^1\frac{2+x}{1+x+x^2}\,dx
=\frac12\log3+\frac{\pi}{2\sqrt3}.
$$

由 Wilson 定理 $m!\equiv-1\bmod r$，且每个可选的 $n!$ 都被 $r$ 整除，故要成为 $k$ 次幂，$-1$ 必须是模 $r$ 的 $k$ 次幂。反之设 $m!K_k=b^k$ 且 $w^k\equiv-1\bmod r$，则 $r\nmid b$ 且 $b^k\equiv-K_k\bmod r$。取 $n=r$ 并选 $t\equiv w/b\bmod r$ 的最小正代表，有 $K_k t^k\equiv1\bmod r$，给出 $a=(K_kt^k-1)/r$，其对数至多 $\log K_k+(k-1)\log r$。对固定 $k$ 和充分大的 $m$，$K_k>1$。

若 $r\equiv1\bmod4$，平方可行。所有 $k\ge3$ 都有 $K_k\ge S^{k-1}\ge S^2$，而 $c_2<1$，故最终以平方最优。当 $r\equiv3\bmod4$ 时，所有偶次幂均不可能，立方可取 $w=-1$，而 $k\ge5$ 时 $K_k\ge S^4$。由 $c_3<2$，最终以立方最优。 □

## 参考文献

<a id="ref1"></a>

**[1]** Maciej Ulas. [Some observations on the Diophantine equation $y^2=x!+A$ and related results](https://doi.org/10.1017/S0004972712000512). *Bulletin of the Australian Mathematical Society* **86** (2012), 377–388. DOI 10.1017/S0004972712000512.

<a id="ref2"></a>

**[2]** Saša Novaković. [Diophantine equations involving double factorials](https://arxiv.org/html/2510.24312v1). arXiv:2510.24312v1 (2025).

<a id="ref3"></a>

**[3]** Florent Tariolle. [A Lean Proof of the Brocard–Ramanujan Conjecture](https://arxiv.org/html/2612.26449v1). arXiv:2612.26449v1 (2026).

<a id="ref4"></a>

**[4]** Kika Zen-U Hotta. [The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers](https://hexagonmath.org/pdf/2612.02559v1). Hexagon 2612.02559v1 (2026).

<a id="ref5"></a>

**[5]** J. Barkley Rosser and Lowell Schoenfeld. [Approximate formulas for some functions of prime numbers](https://doi.org/10.1215/ijm/1255631807). *Illinois Journal of Mathematics* **6** (1962), 64–94. DOI 10.1215/ijm/1255631807.

<a id="ref6"></a>

**[6]** Olivier Ramaré and Robert Rumely. [Primes in arithmetic progressions](https://doi.org/10.1090/S0025-5718-96-00669-2). *Mathematics of Computation* **65** (1996), 397–425. DOI 10.1090/S0025-5718-96-00669-2.

<a id="ref7"></a>

**[7]** Paul Erdős and Richard Obláth. [Über diophantische Gleichungen der Form $n!=x^p\pm y^p$ und $n!\pm m!=x^p$](https://www.renyi.hu/~p_erdos/1937-09.pdf). *Acta Scientiarum Mathematicarum (Szeged)* **8** (1937), 241–255.

<a id="ref8"></a>

**[8]** KABATAN. [$n!+m!=x^p$ $(n>m>1)$ の方程式を解く！](https://mathlog.info/articles/5hRB2D5rYZ3d7h4vabUU) Mathlog，日文网络解答，访问日期为 2026 年 12 月 18 日。

<a id="ref9"></a>

**[9]** B. Brindza and P. Erdős. [On some Diophantine problems involving powers and factorials](https://doi.org/10.1017/S1446788700033255). *Journal of the Australian Mathematical Society, Series A* **51** (1991), 1–7. DOI 10.1017/S1446788700033255.

<a id="ref10"></a>

**[10]** Santiago Pineda Montoya. [Prime orders in sparse factorial expansions and gaps around sums of factorials](https://hexagonmath.org/pdf/2612.02765v1). Hexagon 2612.02765v1 (2026).

<a id="ref11"></a>

**[11]** Pierre Dusart. [Estimates of Some Functions Over Primes without R.H.](https://arxiv.org/pdf/1002.0442) arXiv:1002.0442 (2010).

<a id="ref12"></a>

**[12]** Kevin A. Broughan. [Asymptotic order of the square-free part of $n!$](https://kevinbroughan.nz/papers/nfac2.pdf) *Integers* **2** (2002), A10.

<a id="ref13"></a>

**[13]** Valmir Krasniqi. [The factorial separation conjecture](https://arxiv.org/pdf/2610.25661v1). arXiv:2610.25661v1 (2026).

<a id="ref14"></a>

**[14]** OpenAI. [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). OpenAI Math, 14 December 2026.

<a id="ref15"></a>

**[15]** OpenAI. [Beal’s conjecture and powerful progressions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md). OpenAI Math, family 385. [Lean 4 source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Main.lean), revision `d8a83e95f278` (2026).

<a id="ref16"></a>

**[16]** Alex Berish. [A Lean 4 proof of the Brocard–Ramanujan problem (Erdős 398)](https://doi.org/10.5281/zenodo.25234335). Software, v1.0.0 (2026). DOI 10.5281/zenodo.25234335.

<a id="ref17"></a>

**[17]** Yukun Hu. [Perfect powers adjacent to double factorials](https://doi.org/10.5281/zenodo.25378090). 第 18 稿，Zenodo，2026 年 12 月 18 日。DOI 10.5281/zenodo.25378090。配套[代码与计算记录](https://github.com/MIHUKUAKU/double-factorial-powers/tree/5354fdcdd2bb865a033384e2256e09d1847a029c)，提交 `5354fdc`。

<a id="ref18"></a>

**[18]** Saša Novaković. [A note on some polynomial-factorial Diophantine equations](https://hrcak.srce.hr/en/file/480955). *Glasnik Matematički* **60** (80) (2025), 21–38. DOI 10.3336/gm.60.1.02.

<a id="ref19"></a>

**[19]** Mark Stander. [A spectral approach to the Brocard–Ramanujan problem](https://hexagonmath.org/pdf/2612.02337v2). Hexagon 2612.02337v2 (2026).

<a id="ref20"></a>

**[20]** T. N. Shorey and R. Tijdeman. [On the greatest prime factor of an arithmetical progression](https://doi.org/10.1017/CBO9780511983917.032). In *A Tribute to Paul Erdős*, Cambridge University Press (1990). See also their survey [Prime factors of arithmetic progressions and binomial coefficients](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf), Section 2.1.

© 2026 Yukun Hu. All rights reserved.
