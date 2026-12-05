# Small fractions in the Eisenstein lattice

**Evidence.** Written mathematical proof. The count below concerns residue classes of fractions and makes no assumption about the complexity of finding a representative.

Let $\omega=e^{2\pi i/3}$, $R=\mathbb Z[\omega]$, and $N(z)=|z|^2$. Thus $N(a+b\omega)=a^2-ab+b^2$. Let $\ell>3$ be prime, let $\lambda\in\mathbb F_\ell$ satisfy $\lambda^2+\lambda+1=0$, and let $\rho:R\to\mathbb F_\ell$ send $\omega$ to $\lambda$. Fix a real $h$ with $1\le h<\sqrt{\ell}/2$. Consider the nonzero complex fractions $v/u$ with $u,v\in R$ nonzero and $\max(N(u),N(v))\le h$.

## Injectivity under reduction

Each such fraction has a well-defined nonzero residue $\rho(v)/\rho(u)$, and two such fractions with the same residue are equal as fractions in $\mathbb Q(\omega)$.

**Proof.** If $\rho(z)=0$ then $\rho(z\overline z)=0$, so the integer $N(z)$ is divisible by $\ell$. Every nonzero $z$ in the kernel therefore has norm at least $\ell$. This proves both the denominator and numerator assertions. If the residues of $v/u$ and $v'/u'$ agree, their cross difference $d=vu'-v'u$ lies in the kernel. Multiplicativity of the complex absolute value and the triangle inequality give $|d|\le2h$, so $N(d)\le4h^2<\ell$. We must have $d=0$. Conversely, equal fractions reduce to the same element because denominators are nonzero in the residue field.

## A bound on how many residues occur

Let $M(h)$ be the number of nonzero Eisenstein integers of norm at most $h$. There are at most $M(h)^2/6$ residues represented by these bounded fractions. Indeed all six units $\{\pm1,\pm\omega,\pm\omega^2\}$ act on ordered pairs $(u,v)$ by simultaneous multiplication. Each of the six resulting pairs has the same ratio, the same norm bounds, and is distinct, because $u\ne0$. Count pairs to get the bound; reductions of fractions with a common nonunit factor may identify still more pairs.

For $\ell=13$ and $\lambda=3$, one has $\lambda^2+\lambda+1=13$. At $h=1$ the possible numerators and denominators are precisely the six units. Their ratios are the same six units, with six different reductions by injectivity. In this example $M(1)^2/6=6$ is attained.
