# Rational functions, common poles and large fibres

**Evidence.** Written mathematical proof. Degrees are degrees of morphisms or divisors over an algebraic closure. They count multiplicities. These bounds concern rational representations; they give no running-time bound for evaluating them.

## A zero count and its orbit consequence

On a smooth projective integral curve over an algebraically closed field, a nonconstant rational function $F$ with pole divisor of degree $D$ has at most $D$ distinct preimages of any one value, including infinity. For a finite value $c$, $F-c$ has the same poles as $F$, and its principal divisor has degree zero. The fibre at infinity consists of the poles themselves. Thus constancy at more than $D$ distinct regular points forces constancy of the function. If a permutation of a finite set of points preserves $F$ and has an orbit of length $d$, then $d\le D$. [Degree of a principal divisor, Stacks Project §42.18](https://stacks.math.columbia.edu/tag/02RS)

## Coincidences of two pullbacks

Let $E$ be an elliptic curve over an algebraically closed field with origin $O$. Let $F$ have a unique pole at $O$, of positive order $D$. Let $\alpha,\beta:E\to E$ be separable isogenies of degrees $a,b$ respectively, with **different geometric kernels**. Put $t=|\ker\alpha\cap\ker\beta|$. The number of points $P$ at which both values are finite and $F(\alpha P)=F(\beta P)$ is at most
$$D(a+b-t).$$

**Proof.** A separable isogeny is unramified and has as many distinct geometric kernel points as its degree. The pullbacks of $F$ have poles of order $D$ at their respective kernel points. At a point in both kernels the pole order of their difference is at most $D$. At a point in exactly one kernel the difference has a pole of order exactly $D$. The second kind of point exists by the distinct-kernel hypothesis, so the difference is a nonzero rational function. Its total pole degree is at most $D|\ker\alpha\cup\ker\beta|=D(a+b-t)$. Distinct finite coincidences give distinct zeros. The zero count proves the bound.

For example, suppose $H$ is a cyclic subgroup of prime order $n$, $\alpha$ acts bijectively on $H$, and $\beta(P)=[u]\alpha(P)$ for $P\in H$ with $u\ne0\bmod n$. If $F([u]Q)=F(Q)$ for every $Q\in H\setminus\{O\}$, there are at least $n-1$ finite coincidences. Under the hypotheses above, $D(a+b-t)\ge n-1$. This exhibits the role of the common pole even when all that is known is $t\ge1$.

## Arbitrary pole divisors

Let $\alpha,\beta$ be **commuting separable isogenies** of degrees $a,b$, with $\max(a,b)>1$. Assume $\ker(\alpha^j)\cap\ker(\beta^j)=\{O\}$ for each positive integer $j$. For every nonconstant rational function $F$ of degree $D$ on $E$, the functions $F\circ\alpha$ and $F\circ\beta$ are distinct. Hence they have at most $D(a+b)$ finite coincidences.

**Proof.** Interchange $\alpha,\beta$ if necessary to have $a>1$. Suppose the two pullbacks agree. As maps to the projective line the equality then holds everywhere, including above infinity. Fix $A\in E$. For any $P$ with $\alpha^jP=A$, the $j+1$ points $\alpha^{j-i}\beta^iP$, $0\le i\le j$, have a common $F$-value. Indeed each consecutive pair has the form $\alpha B,\beta B$ by commutativity. The fibre of $\alpha^j$ above $A$ has $a^j$ distinct points since $\alpha^j$ is separable. Their images under $\beta^j$ are distinct by the kernel-intersection hypothesis. Thus the fibre of $F$ above $F(A)$ contains at least $a^j$ points for every $j$, contradicting its degree. The difference of the pullbacks is now nonzero. Their pole degrees are $Da$ and $Db$ by multiplication of degrees, so the claimed zero bound follows.

This formulation makes the kernel hypothesis explicit. A sufficient condition is that the isogenies belong to a commutative endomorphism ring and their $j$th powers generate the unit ideal for each $j$. A Bézout identity then kills every common kernel point. These results use only standard facts on separable isogenies and divisor degrees. [J. S. Milne, *Elliptic Curves*, second edition](https://jmilne.org/math/Books/EC2.pdf)

## An even divisor over a finite field

Let $E/\mathbb F_q$ have odd group order. For $g\in\mathbb F_q(E)^\times$, every valuation of $g$ at a geometric point is even if and only if $g=c h^2$ for $c\in\mathbb F_q^\times$ and $h\in\mathbb F_q(E)^\times$.

**Proof.** The reverse implication follows from additivity of valuations. In the forward direction write $\operatorname{div}g=2D$ with $D$ a degree-zero divisor fixed by Frobenius. Its class in $\operatorname{Pic}^0(E_{\overline{\mathbb F}_q})\simeq E(\overline{\mathbb F}_q)$ corresponds to a point fixed by Frobenius and killed by $2$. Odd group order forces that point to be $O$. Thus $D$ is principal over the algebraic closure. To see descent explicitly, choose a local parameter at the rational point $O$ defined over $\mathbb F_q$. Normalize a function with divisor $D$ so its leading Laurent coefficient there is one. Applying the coefficient Frobenius preserves the divisor and this normalization, so the function, say $h$, is fixed: two functions with the same divisor differ by a nonzero constant. Therefore $h$ is defined over $\mathbb F_q$, and $g/h^2$ is a nonzero constant of $\mathbb F_q$. [Degree-zero divisor classes on an elliptic curve, Milne](https://jmilne.org/math/Books/EC2.pdf)
