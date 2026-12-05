# The degree of a polynomial certificate

**Evidence.** Written mathematical proof based on the standard normal-form theorem for Gröbner bases. This result measures a degree in a specified representation of a certificate.

Let $R=K[x_1,\dots,x_m]$ over a field. Let $I$ be a **proper** ideal with a finite Gröbner basis $C$ of nonzero polynomials, for a monomial order compatible with total degree. Let $S\in R$ be nonzero. For $D\ge0$, let $M_D$ be the $K$-linear span of $ug$ with $g\in C\cup\{S\}$ and $u$ a monomial such that $\deg u+\deg g\le D$. Define $d$ to be the least $D$ with $1\in M_D$, or infinity if the set is empty.

If the class of $S$ is a unit in $R/I$ and $h$ is the normal form of its inverse, then
$$d=\deg S+\deg h.$$
If the class of $S$ is a nonunit, then $d=\infty$.

**Proof.** Division by $C$ replaces a leading monomial by smaller monomials. Degree compatibility implies that the total degree never rises during this division. Thus taking the normal form cannot increase degree. When a polynomial $f\in I$ is divided, it has zero remainder and is written as a sum of monomial multiples of elements of $C$, each of degree at most $\deg f$.

A representation of $1$ in $M_D$ gives $1=tS+\sum_{g\in C}a_g g$ with $\deg t\le D-\deg S$. In the nonzero ring $R/I$, the class of $t$ must be the inverse of the class of $S$. This proves the nonunit case and shows $\deg h\le\deg t$ in the unit case. Conversely $hS-1\in I$. Divide this polynomial by $C$ as above. The resulting certificate for $1$ has degree at most $\deg h+\deg S$, including the case $hS-1=0$, when the empty sum suffices.

**Example.** Take $I=(x^3)$ in $K[x]$ and $S=1+x$. The inverse has normal form $1-x+x^2$ in every characteristic. The certificate $1=(1-x+x^2)(1+x)-x^3$ has degree three. The theorem proves minimality. If $S=x$ in the same example, it is a nonunit and no polynomial certificate for $1$ exists. This identity concerns static linear combinations in $M_D$ and does not bound the number of steps of a polynomial-system solver.

## A small restriction on cyclic inverses

Fix $N\ge3$ and let $f\in K[u]$ be nonconstant, with $1\le\deg f\le2$, and invertible in $K[u]/(u^N-1)$. At least one of the coefficients of $u^{N-2},u^{N-1}$ in the representative $g$ of $f^{-1}$ of degree below $N$ must be nonzero.

**Proof.** If both vanish then $\deg g\le N-3$ and $\deg(fg)\le N-1$. The congruence $fg\equiv1\bmod (u^N-1)$ forces literal equality $fg=1$ in $K[u]$. This contradicts $\deg f>0$. In particular, if $N=2^s$ with $s\ge2$, the inverse has a nonzero coefficient at an exponent with at least $s-1$ ones in its binary expansion. The two possible exponents are $2^s-2$ and $2^s-1$.
