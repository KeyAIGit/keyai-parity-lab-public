# What a symmetric observation can distinguish

**Evidence.** Written mathematical proof. All probabilities below are taken over the explicitly stated finite distribution. No assumption about computational cost is needed.

## Paired observations

Let $X$ be a nonempty finite set, let $\iota$ be a fixed-point-free involution of $X$, and let $t:X\to\{-1,1\}$ satisfy $t(\iota x)=-t(x)$. If $S:X\to Y$ satisfies $S(\iota x)=S(x)$, then every rule taking only $S(x)$ as input has accuracy exactly $1/2$ on uniform $X$. The rule may randomize independently of $x$ given $S(x)$, and is required to return a sign on every input.

**Proof.** Partition $X$ into pairs $\{x,\iota x\}$. The two inputs in each pair give the same distribution of predicted signs. If the probability of predicting $t(x)$ on one is $p$, the probability of predicting $t(\iota x)$ on the other is $1-p$. Each pair contributes one expected success. The identical pairing shows $\sum_x F(x)t(x)=0$ for every complex-valued $F$ that is constant on these pairs.

For the additive cyclic group of odd order $n\ge3$, let $X$ consist of the nonidentity elements, label $j$ by $(-1)^j$ using $1\le j<n$, and take $\iota(j)=n-j$. The hypotheses hold because $j$ and $n-j$ have opposite parity. Including the identity with positive label makes the largest possible success rate $(n+1)/(2n)$ for a negation-invariant observation. The pairs still contribute exactly $(n-1)/2$ expected successes, and the identity contributes at most one. The constant positive rule attains the upper bound. On a Weierstrass elliptic curve the $x$ coordinate has the same value at a point and its negative, so the first assertion applies to every total rule whose entire input is a function of that coordinate on an odd cyclic subgroup away from the identity.

## A shifted symmetry with explicit exceptional points

Let $G=\mathbb Z/n\mathbb Z$ with $n$ odd. Write $\sigma(k)=(-1)^k$ for the canonical representative $0\le k<n$. Let $c$ be an integer with $2|c|<n$ and let $I(k)=2c-k\bmod n$. Use the following sets of representatives:
- For $c>0$, let $W=\{1,\ldots,2c\}$.
- For $c<0$, let $W=\{n+2c,\ldots,n-1\}$.
- For $c=0$, let $W$ be empty.

Set $U=G\setminus(W\cup\{0\})$. Then for any $F:G\to\mathbb C$,

$$
\sum_{k\ne0}\sigma(k)F(k)=
\sum_{k\in W}\sigma(k)F(k)+
\frac12\sum_{k\in U}\sigma(k)\big(F(k)-F(I(k))\big).
$$

**Proof.** For every representative $k\in U$, the representative of $I(k)$ equals $n+2c-k$. For $c\ge0$ the interval $U$ runs from $2c+1$ to $n-1$. For $c<0$ it runs from $1$ to $n+2c-1$. The displayed reflection preserves each of these intervals, including the empty case. Its two terms have opposite parity since $n+2c$ is odd. Changing variables by $I$ gives $\sum_{U}\sigma(k)F(k)=-\sum_{U}\sigma(k)F(I(k))$. Averaging the two expressions proves the identity.

If $|F|\le1$ and $F(I(k))=F(k)$ throughout $U$, the absolute sum is at most $2|c|$. When $c\ne0$ and $F(c)=0$, with $c$ interpreted in $G$, the bound improves to $2|c|-1$ because $c\in W$. For example, with $n=7,c=-2$ one has $W=\{3,4,5,6\}$ and $U=\{1,2\}$. The two terms on $U$ cancel under the stated invariance.
