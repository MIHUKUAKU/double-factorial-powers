# 素因数坐标导数 18　双阶乘相邻的完全幂

ai4math · 2026-12-18 · 研究预稿 · 尚未同行评审

**Lean 4 核验范围。** 定理 `DoubleFactorial.classification_relative` 在四项显式输入下证明了 $x\ge1$、$y,k\ge2$ 时距离恰为 1 的完整分类。输入为 Rosser–Schoenfeld 和 Ramaré–Rumely 的两组素数估计，以及 Hotta 的两项谱估计特例。四项输入尚未在本工程内证明。全部有限排除已接入主定理，公理报告含 14 项 `native_decide` 依赖，需信任原生编译计算。距离 0 的附带结论与附录 B 未纳入该定理。

## 1　问题与答案

普通阶乘每次减 1，双阶乘每次减 2。例如 $6!!=6\cdot4\cdot2=48$，$7!!=7\cdot5\cdot3\cdot1=105$。给定正整数 $x$，在 $x!!$ 两侧各走一步，什么时候能碰到完全幂？

**定理。** 以第 2 节所列谱高度结果为输入，方程

$$
|x!!-y^k|=1,\qquad x\ge1,\quad y,k\ge2
$$

的全部整数解为

| $x$ | $x!!$ | 相邻的完全幂 | $(y,k)$ |
|---:|---:|---:|---|
| 3 | 3 | 4 | $(2,2)$ |
| 4 | 8 | 9 | $(3,2)$ |
| 5 | 15 | 16 | $(4,2)$ 和 $(2,4)$ |
| 6 | 48 | 49 | $(7,2)$ |

所有解都在加号一侧。限定 $y\ge2$ 排除了 $2!!-1=1$。若采用 $0!!=1$ 的约定，允许 $x=0$ 也不会增加解。

**先例与范围。** Ulas [1] 在式 (3.1) 研究 $y^2=x!!+A$。定理 3.1 对平方常数 $A$ 在 Hall 猜想下给出有限性。Novaković [2] 定理 1.7 在 abc 假设下研究含双阶乘的更一般多项式方程，固定 $k$ 可取多项式 $y^k\mp1$。Tariolle [3] 处理普通阶乘。Hotta [4] 给出了能处理普通阶乘与完全幂间距的两个定向估计。这里将估计用于双阶乘，难点是奇双阶乘丢掉了所有的 2，其他小素数的指数也有变化。

本文采用 [4] 的命题 4.2、4.3 作为外部数学输入，附录 A 给出从 [3] 命题 2 到所需特例的参数核对。有限部分由 Lean 验证，所附 Python 和 C++ 程序提供独立复核。外部形式化项目未在本工程中重新编译。本文不对优先权作判断。附录 B 独立处理两个普通阶乘的和与差。

## 2　把素数坐标的重复次数放进估计

记 $\log$ 为自然对数，$v_p(D)$ 为素数 $p$ 在 $D$ 中的指数，$\theta(z)=\sum_{p\le z}\log p$。对表中的任意一行 $J$，定义

$$
W_J(D)=\sum_{p\mid D}J_{v_p(D)}\log p.
$$

下表数值均需除以 1000，指数超过 10 时沿用第 10 列。两行的权重都随指数增加而减小。

| 指数 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | ≥10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $1000E$ | 736 | 472 | 400 | 328 | 270 | 230 | 199 | 173 | 154 | 138 |
| $1000V$ | 829 | 657 | 536 | 415 | 323 | 266 | 226 | 197 | 174 | 157 |

以下摘取 [4] 中所需的两个结论。

- **相近平衡的两个因子。** 若 $B,C$ 为互素且不同的正整数，$P=BC$，$\max(B,C)\le3\sqrt P$，则
  $$0.069\log P<W_E(P)+\tfrac23\log|C-B|+20.\tag{1}$$
- **一个相邻数是高次幂。** 若 $F,C$ 是相邻正整数，$C=y^k$，$k\ge5$，则
  $$0.0946\log F<W_V(F)+20.\tag{2}$$
  这里 $C$ 的所有非零素数指数均至少为 5，所以 [4] 式 (14) 的 $R_5(C)=1$。

整个证明中令 $n$ 表示乘积的项数，$F$ 为以下两者之一。

$$
F=(2n-1)!!\quad\text{或}\quad F=(2n)!!.
$$

由 $\log t$ 的凹性，在每个区间 $[2j-2,2j]$ 上的平均值不大于中点函数值 $\log(2j-1)$。求和后，结合算术几何平均不等式，

$$
n\big(\log(2n)-1\big)\le\log F\le n\log(n+1).\tag{3}
$$

第一个区间的积分按反常积分理解。另用 Rosser–Schoenfeld [5] 定理 9、10，

$$
\theta(z)<1.01624z\quad(z>0),\qquad
\theta(z)>0.98z\quad(z\ge7481).
$$

## 3　平方情形

### 3.1　减号与偶双阶乘

$x\ge5$ 时 $3\mid x!!$，于是 $x!!-1\equiv2\bmod3$ 不可能是平方。$x=1,2,3,4$ 的减号值分别为 $0,1,2,7$，也没有符合要求的解。

若 $F=(2n)!!=2^n n!$ 且 $F+1=y^2$，在 $n\ge10^5$ 时 $y$ 为奇数。取 $B=(y-1)/2$、$C=(y+1)/2$。两因子相邻、互素，且较大者不超过 $3\sqrt{BC}$。$P=F/4$ 的素因子均不超过 $n$。由式 (1)，

$$
0.069\log F<0.736\cdot1.01624n+21.
$$

而式 (3) 给出 $\log F>11n$，矛盾。因此只需检查 $1\le n<10^5$。

### 3.2　奇双阶乘

现在 $F=(2n-1)!!$，若 $F+1=y^2$，则 $y$ 为偶数，$B=y-1,C=y+1$ 为互素奇数。两数相差 2，$P=BC=F$，且 $C\le 3\sqrt F$。式 (1) 给出

$$
0.069\log F<W_E(F)+21.\tag{4}
$$

对 $n\ge10^8$ 令 $X=2n-1$。若奇素数 $p\le X/(2j-1)$，则 $p,3p,\ldots,(2j-1)p$ 都出现在奇双阶乘中，故 $v_p(F)\ge j$。因此

$$
W_E(F)\le E_1\theta(X)
-\sum_{j=2}^{10}(E_{j-1}-E_j)\theta\left(\frac X{2j-1}\right).
$$

这可以逐个素数核对。初始权重给 $E_1$，每达到一层就扣除相应的权重差。右边额外计入素数 2 的正权重，仍为上界。

因 $X/19>7481$，有

$$
\begin{aligned}
\frac{W_E(F)}X
&<1.01624 E_1-0.98\sum_{j=2}^{10}\frac{E_{j-1}-E_j}{2j-1}\\
&=\frac{807610004177}{1299065625000}<0.622.
\end{aligned}
$$

从而式 (4) 的右边小于 $1.244n+21$。左边由式 (3) 大于 $0.069\cdot18.1n=1.2489n$，矛盾。这里用到 $\log(2\cdot10^8)>19.1$。

这一处必须真正用到指数。若把每个奇素数一律按出现一次计费，右边只能保证小于约 $1.496n+21$，上述截止点就不够了。

### 3.3　剩余范围的整数核验

程序 check-double-factorial-18.cpp 依次乘入 $2n-1$ 或 $2n$，只保存模数下的余数。先列出模 $65536$ 的所有平方剩余，再使用奇素数 $p$。对 $z\equiv F+1\bmod p$，当 $z=0$ 或 $z^{(p-1)/2}\equiv1\bmod p$ 时保留。这一步可能暂时保留非平方，但不会误删平方。每个模数下的乘积从头递推，中间被排除的下标仍参与后续乘法。

| 乘积 | 初始项数 | 模 $65536$ 后 | 从 $3\cdot10^8$ 以上开始所用素数个数 | 最终项数下标 $n$ |
|---|---:|---:|---:|---|
| $(2n)!!$ | 99,999 | 99,998 | 17 | 2，3 |
| $(2n-1)!!$ | 99,999,999 | 10,424,804 | 26 | 2，3 |

另从 $2\cdot10^8$ 以上开始，分别用了 17 和 23 个素数，得到相同的下标。这里的 $n$ 是项数，所以对应的 $x$ 分别是 $4,6$ 与 $3,5$。最后直接检验平方恒等式。程序用试除确认模数为素数，所有模乘在无符号 64 位整数范围内。

## 4　排除全部奇素数次幂

若指数有奇素因子，可以把其余部分吸收进底数。以下假定 $k$ 是奇素数且 $y^k=F+\sigma$，其中 $\sigma\in\{1,-1\}$。

**关键整除关系。** 对奇素数 $p\mid F$，如果 $k\nmid p(p-1)$，那么

$$
p^{v_p(F)}\mid y-\sigma.\tag{5}
$$

事实上 $y^k\equiv\sigma^k\bmod p^e$，$e=v_p(F)$，而模 $p^e$ 的单位群阶为 $p^{e-1}(p-1)$，与 $k$ 互素。由欧拉定理，取 $k$ 次幂在该群上可逆，故式 (5) 成立。这一步同时处理正负两种情况。

在 $n$ 项公差为 2 的乘积中，每 $p$ 项至少出现一个 $p$ 的倍数，故 $v_p(F)\ge\lfloor n/p\rfloor$。对任意一组满足 $k\nmid p(p-1)$ 的奇素数，取其中的 $p\le n$，由式 (3)、(5) 得到

$$
\sum_p\left(\frac1p-\frac1n\right)\log p
\le\frac{\log(y-\sigma)}n
\le \frac{\log(n+1)}k+\frac{\log 3}n .\tag{6}
$$

最后一步来自 $y-\sigma\le (F+1)^{1/k}+1\le3(n+1)^{n/k}$。

### 4.1　立方

当 $k=3$ 时取全部 $5\le p\le n$、$p\equiv2\bmod3$ 的素数。记

$$
\Theta(t)=\sum_{\substack{5\le p\le t\\p\equiv2\pmod3}}\log p,\qquad
I(n)=\int_5^n\frac{\Theta(t)}{t^2}\,dt.
$$

交换有限求和与积分可知，$I(n)$ 就是式 (6) 左边。Ramaré–Rumely [6] 定理 1、2 给出 $\Theta(t)>0.47t$ 对 $t\ge10^4$ 成立。具体地，包含 2 的标准 $\theta(t;3,2)$ 与 $t/2$ 的误差，在 $10^4\le t\le10^{10}$ 不超过 $2.072\sqrt t$，在 $t\ge10^{10}$ 不超过 $0.004560t/2$。再扣除 $\log2$ 即得。

前 616 枚符合要求的素数给出 $I(10^4)>3.17$。第 5 节说明如何用有理数核验。因此对 $n\ge10^4$，

$$
I(n)>3.17+0.47\log(n/10^4)>
\frac{\log(n+1)}3+\frac{\log3}n .
$$

第二个大于号在 $10^4$ 时成立，左边的导数 $0.47/n$ 大于右边的导数。与式 (6) 矛盾。

### 4.2　奇素数 $k\ge5$

若 $n\ge10^8$，则 $F$ 的素因子都不超过 $2n$，故式 (2) 右边至多为

$$
0.829\cdot 1.01624\cdot 2n+20.
$$

左边由式 (3) 大于 $0.0946\cdot18.1n$，矛盾。

若 $10^4\le n<10^8$，在式 (6) 中只取 $3\le p\le2000$ 且 $p\not\equiv0,1\bmod k$ 的素数。用有理数逐项核对得

$$
\sum_{\substack{3\le p\le2000\\ p\not\equiv0,1\pmod k}}
\left(\frac1p-\frac1{10000}\right)\log p>4 .
$$

对 $k>2000$，所有表内素数都符合条件，只需检查一次。左边的下界在 $k=5$ 时最小。式 (6) 右边却至多为 $\log(10^8)/5+(\log3)/10^4<3.685$。

### 4.3　$1\le n<10^4$ 的核验

对 $k\ge41$，素数 3 满足式 (5)。当 $n\ge3$ 时，

$$
y\ge3^{\lfloor n/3\rfloor}-1\ge2^{\lfloor n/3\rfloor}.
$$

程序以整数位数核对 $F+1<2^{41\lfloor n/3\rfloor}$。当 $n=1,2$ 时 $F+1\le9<2^{41}$。

余下 $3\le k<41$ 的奇素数次幂，用式 (5) 构造

$$
T_k=\prod_{\substack{3\le p\le2000\\p\not\equiv0,1\pmod k}}
p^{v_p(F)} .
$$

有 $y\ge T_k-1$。若仅看二进制位数已能断定 $(T_k-1)^k>F+1$，直接排除。否则对 $F+1$ 和 $F-1$ 求整数 $k$ 次根后回代。偶双阶乘有 199 对 $(n,k)$ 需要回代，奇双阶乘有 15 对，没有解。

所以指数只能是 2 的幂。第 3 节已确定相邻的平方只有 $4,9,16,49$，其中只有 $16$ 还能写成四次幂。定理得证。

**把距离 0 也包括进来。** 由 Bertrand 定理，$n\ge2$ 时在 $(n,2n)$ 中有奇素数，恰好一次整除 $(2n-1)!!$。对 $n\ge4$，在 $(n/2,n]$ 中有奇素数恰好一次整除 $2^n n!$。直接检查较小下标，$x!!=y^k$ 仅有 $4!!=2^3$。因此把题目改为距离至多 1，恰好多一组解。

## 5　复核说明

将两个程序放在同一目录，使用 Python 3.9 或更新版本及支持 C++17 的编译器。程序只用标准库。

~~~sh
python3 check-prime-cube-18.py
clang++ -O3 -std=c++17 check-double-factorial-18.cpp -o /tmp/double18
/tmp/double18
/tmp/double18 200000000
~~~

Python 脚本在求和处以有理数 $\frac{69}{3200}\lfloor\log_2(p^{32})\rfloor$ 代替 $\log p$，这是下界，因为 $\log2>0.69$。整数二进制位数给出精确的下取整。立方积分起点所得下界大于 $3.2266$，第 4.2 节的统一下界大于 $4.1726$。打印时的小数舍入不参与断言。程序还检验附录 A 的有限得分和附录 B 的候选。

## 附录 A　谱估计中的参数和适用条件

这里按 [4] 第 3、4 节核对式 (1)、(2) 真正使用的情形。两者都只需 $|B-C|=1$ 或 2。记 $P=BC$，$H=\log\max(B,C)$。取

$$
a=\sqrt C+\sqrt B,\quad b=\sqrt C-\sqrt B,\quad z=a/b.
$$

由 $ab=C-B$，以及 $z-1=2\sqrt B/b,\ z+1=2\sqrt C/b$，可应用 [3] 的命题 2。所有共轭把 $z$ 送到 $z$ 或 $z^{-1}$，这两个值不同且不为 $0,\pm1$。由 $(B,C)=1$ 及 $a\pm b$ 的表达式，有限处的较小赋值至多是 $v_p(2)$。因而取上限函数 $\mathrm{cap}(p)=2v_p(2)/3$，高度参数 $H/3+10$，复嵌入的代价不超过 $H/3+(5/3)\log2$。

对于 $p\mid P$，两数 $a,b$ 都是单位。[3] 式 (5) 的局部证明在此仍适用，靠近相应的 $1$ 或 $-1$ 的深度至少为 $m/2$，导子的赋值至少为 $m/2-1$，其中 $m=v_p(P)$。取 $q=13/4$，$r_0=q(3/4)^{1/4}$，$r_1=q(1/12)^{1/4}$。下标 0、1 分别对应 $p\mid B$ 和 $p\mid C$。

对于 $p\ne3$，$m=1,2$ 时用 Light 条件取 $G_i(1)=-1/2,\ G_i(2)=0$。在 $3\le m\le10$ 时用 Active 条件，

$$
d=m/2-1,\quad c=\min(m/2,(1+r_i)d/2),\qquad
G_i(m)=\frac{2(\sqrt{r_i d(2c-d)}-c)}{q-1}.
$$

当 $m>10$ 时，将 $m=10$ 的两个参数同时增加 $(m-10)/2$。由 $\sqrt{(u+h)(v+h)}\ge\sqrt{uv}+h$，每增加一阶，得分至少增加 $\lambda_i=(\sqrt{r_i}-1)/(q-1)$。对 $1\le m\le10$ 用有理下界检验、随后用斜率延拓，得到

$$
\begin{aligned}
(G_0(m)+G_1(m))/2&\ge 0.23567m-E_m,\\
G_0(m)&\ge0.328488m-V_m,\\
G_1(m)&\ge0.09949m\quad(m\ge5).
\end{aligned}
$$

脚本用 $r_i$ 向下取整后的值选择 $c$，仍在允许范围内，又以同一个下界计算根号，故是可用的分数。

在 $p=3$ 处，若 $m\ge5$ 则取 $c=d=(m-5)/2$，得到至少 $(m-5)\lambda_i$。若 $1\le m\le4$ 则以 Inactive 条件取 $-3/2$。相较上述所需下界，额外扣 3 足够。对于 $p\nmid P$，奇素数处两个根号的导子都是整的，且 $p\nmid C-B$，可在 $p>3$ 取零分、在 3 处取 $-3/2$。若 $2\nmid P$，较小赋值至多为 1，导子赋值至少为 $-1$，再用 $ab=C-B$，两者的相对损失均至多为 2，取分数 $-2$。这些正是 [4] 第 3.3 节的特殊情况。

将 2、3 处的代价与 [3] 命题 2 的常数合并，除 $H/3$ 外的常数小于 19。交换 $B,C$ 两个方向后取平均，利用 $H\le(\log P)/2+\log3$ 和 $0.23567-1/6>0.069$，得到式 (1) 所需的特例，甚至可省去差为 2 时的额外对数项。保留单向且 $B=F,C=y^k$ 时，用 $H\le\log F+\log2,\ \log C\ge\log F-\log2$ 及 $0.328488+0.09949-1/3>0.0946$ 得式 (2)。

## 附录 B　两个普通阶乘的和与差

**另一个问题。** 设 $n>m\ge2$，$\sigma=\pm1$。若一个正整数的每个素因子都至少出现两次，称其为幂满数。这里的结论完全独立于谱估计。

| 幂满数 | 素因数分解 | 是否为完全幂 |
|---|---|---|
| $3!-2!=4$ | $2^2$ | 是 |
| $3!+2!=8$ | $2^3$ | 是 |
| $5!+4!=144$ | $2^4 3^2$ | 是 |
| $13!-10!=6\,223\,392\,000$ | $2^8 3^4 5^3 7^4$ | 否 |

这四行给出全部幂满数。最后一行的指数最大公因数是 1。加号的最小下标 $m\ge5$ 时再无幂满数，减号的起点则是 $m\ge11$。两个界都不能降低。

Erdős–Obláth [7] 第 255 页在定理 4 后列出完全幂候选，包括另一个允许相同下标的等式 $2!+2!=4$。加号完全幂已见 KABATAN [8] 的解答，所用基本思路相同。Brindza–Erdős [9] 的定理 1 研究任意固定项数的阶乘和。Pineda Montoya [10] 命题 3.5 也给出了更一般情形的显式门槛。以下计算针对两项、单位系数及两种符号，不解决不限制项数的 Erdős 第 1108 题。

### B.1　只需检查有限多对下标

置 $Q=n!/m!$，令 $q$ 为大于 $m/2$ 的最小素数，由 Bertrand 定理有 $q\le m$。写

$$
S=\prod_{m/2<p\le m}p.
$$

区间内的每个素数在 $m!$ 中恰出现一次。若 $m!(Q+\sigma)$ 幂满，就必须有 $S\mid Q+\sigma$。一旦 $n\ge2q$，$Q$ 中便有因子 $2q$，使 $q\nmid Q+\sigma$。故必有 $m<n<2q$。

下面证明 $m\ge6000$ 时不可能。写 $x=m/2,\ L=\log x>8$。由 Dusart [11] 定理 6.9 式 (6.5)，在 $z\ge3000$ 时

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

与 $S\mid Q+\sigma$ 矛盾。

### B.2　最后的七个候选

对 $2\le m<6000$，程序用 $Q\bmod S$ 的递推检验 $m<n<2q$，两种符号合计 117318 个三元组。只剩表中四个和下列三个。

$$
8!-6!=39600,\quad 9!+6!=363600,\quad 12!+10!=482630400.
$$

这三个数分别恰被 $11,101,19$ 整除一次。表中四个数直接分解，分类得证。

### B.3　系数放大到什么程度，才可能补齐指数

再让 $m+1=r$ 为奇素数，允许自由选择 $n>m$ 和正整数 $a$。分别记 $A_{\rm full}(m)$ 与 $A_{\rm pow}(m)$ 为使 $a n!+m!$ 成为幂满数及完全幂的最小正整数 $a$。当 $m\to\infty$ 时，有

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

**证明。** 幂满仍要求 $S\mid aQ+1$，因此仍有 $n<2q$。使用 Dusart [11] 命题 6.8 的素数短区间界，$q\le (m/2)(1+1/(25\log^2(m/2)))$ 对充分大的 $m$ 成立。因此对全部可行 $n$ 一致有 $\log Q=O(m/\log m)=o(m)$。素数定理给出 $\log S\sim m/2$，故 $a\ge (S-1)/Q$ 已给出第一个下界。

取 $n=r$，则 $Q=r$。取 $1\le u,t<r$ 分别代表 $S^{-1}$ 和 $u^{-1}$ 模 $r$ 的剩余类。$S t^2u^3\equiv1\bmod r$，令 $a=(S t^2u^3-1)/r$。由于 $m!S$ 已是幂满数，所得 $a n!+m!=m!St^2u^3$ 也幂满，且 $\log a\le\log S+4\log r$。这给出第一个上界。

为补成 $k$ 次幂，令

$$
K_k=\prod_{p\le m}p^{(-v_p(m!))\bmod k},
$$

余数取 $0,\ldots,k-1$。精确的条件是 $aQ+1=K_k t^k$，所以 $a\ge (K_k-1)/Q$。对固定 $k$，有

$$
\log K_k=(c_k+o(1))m,\qquad
c_k=\sum_{j=1}^{\infty}\frac{(-j)\bmod k}{j(j+1)}.
$$

事实上固定 $J$，对 $1\le j\le J$，充分大的 $m$ 上区间 $(m/(j+1),m/j]$ 中的素数在 $m!$ 中恰出现 $j$ 次。逐段用素数定理，余项至多为 $(k-1)\theta(m/(J+1))$，再令 $J$ 趋于无穷。特别地 $c_2=\log2$，参见 [12]。从 $1/(j(j+1))=\int_0^1 x^{j-1}(1-x)\,dx$ 得

$$
c_3=\int_0^1\frac{2+x}{1+x+x^2}\,dx
=\frac12\log3+\frac{\pi}{2\sqrt3}.
$$

由 Wilson 定理 $m!\equiv-1\bmod r$，且每个可选的 $n!$ 都被 $r$ 整除，故要成为 $k$ 次幂，$-1$ 必须是模 $r$ 的 $k$ 次幂。反之设 $m!K_k=b^k$ 且 $w^k\equiv-1\bmod r$，则 $r\nmid b$ 且 $b^k\equiv-K_k\bmod r$。取 $n=r$ 并选 $t\equiv w/b\bmod r$ 的最小正代表，有 $K_k t^k\equiv1\bmod r$，给出 $a=(K_kt^k-1)/r$，其对数至多 $\log K_k+(k-1)\log r$。对固定 $k$ 和充分大的 $m$，$K_k>1$。

当 $r\equiv1\bmod4$ 时平方可行，所有 $k\ge3$ 都有 $K_k\ge S^{k-1}\ge S^2$，所需系数最终比平方更大。当 $r\equiv3\bmod4$ 时，所有偶次幂均不可能，立方可取 $w=-1$，而 $k\ge5$ 时 $K_k\ge S^4$，最终立方最省。证毕。

前两节在固定的两项上寻找指数 1 的坐标。本节将每个坐标补到下一个允许的指数，所需的最小倍数为 $K_k$，并由一个模 4 条件决定最小代价。这给出了加法同余与乘法坐标联用的具体例子。

## 参考资料

1. M. Ulas，[Some observations on the Diophantine equation y² = x! + A and related results](https://doi.org/10.1017/S0004972712000512)，式 (3.1)、定理 3.1。
2. S. Novaković，[Diophantine equations involving double factorials](https://arxiv.org/abs/2510.24312)，定理 1.7。
3. F. Tariolle，[A Lean Proof of the Brocard–Ramanujan Conjecture](https://arxiv.org/html/2612.26449v1)，命题 2 与式 (5)。
4. K. Z.-U. Hotta，[The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers](https://hexagonmath.org/pdf/2612.02559v1)，第 3 至 5 节，特别是引理 4.1、命题 4.2 和 4.3。预印本。
5. J. B. Rosser 与 L. Schoenfeld，[Approximate formulas for some functions of prime numbers](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)，定理 9、10。
6. O. Ramaré 与 R. Rumely，[Primes in arithmetic progressions](https://ramare-olivier.github.io/Maths/rumely.pdf)，定理 1、2 及定理 1 后关于模数不超过 13 的数值。
7. P. Erdős 与 R. Obláth，[1937 年原文](https://www.renyi.hu/~p_erdos/1937-09.pdf)，第 254 至 255 页。
8. KABATAN，[两个阶乘的和为完全幂的分类](https://mathlog.info/articles/5hRB2D5rYZ3d7h4vabUU)，Mathlog。
9. B. Brindza 与 P. Erdős，[On some diophantine problems involving powers and factorials](https://doi.org/10.1017/S1446788700033255)，定理 1。
10. S. Pineda Montoya，[Prime orders in sparse factorial expansions and gaps around sums of factorials](https://hexagonmath.org/pdf/2612.02765v1)，命题 3.5。预印本。
11. P. Dusart，[Estimates of some functions over primes without R.H.](https://arxiv.org/pdf/1002.0442)，命题 6.8 和定理 6.9。
12. K. A. Broughan，[Asymptotic order of the square-free part of n!](https://kevinbroughan.nz/papers/nfac2.pdf)。

