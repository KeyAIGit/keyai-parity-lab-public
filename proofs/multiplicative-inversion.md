# Multiplicative character inversion at zero

**Written proof.** A sum over a finite field can mix two different character groups. The zero element belongs to the domain of the additive characters. The multiplicative characters have domain $\mathbb F_p^\times$. The following calculation shows the term lost if one silently identifies these domains.

Let $p$ be prime, let $\psi$ be a nontrivial additive character of $\mathbb F_p$, and let $W:\mathbb F_p\to\mathbb C$ be any weight. For each complex multiplicative character $\chi$ put
$\tau(\overline\chi)=\sum_{z\ne0}\overline{\chi(z)}\psi(z)$.
For $a\ne0$ one has
$$
\sum_x W(x)\psi(ax)=W(0)
+\frac{1}{p-1}\sum_\chi \tau(\overline\chi)\chi(a)
                 \sum_{x\ne0}\chi(x)W(x).
$$

**Proof.** For $y\ne0$, expand $(p-1)^{-1}\sum_\chi\tau(\overline\chi)\chi(y)$. After exchanging the sums, multiplicative character orthogonality leaves just the summand $z=y$, giving $\psi(y)$. Apply this to $y=ax$ for each $x\ne0$. At $x=0$ the additive character has value one, which contributes $W(0)$ separately. At $a=0$ the defining expression equals $\sum_xW(x)$ directly.

For instance, if $W(0)=1$ and all other weights vanish, the left side is one for every $a$, while the multiplicative sum alone is zero. The related [second-moment identity](second-moments.md) uses additive orthogonality and includes the zero fibre from the outset.

This identity gives the finite Mellin inversion underlying the lab's character-sum note. Bounds on individual sums require further hypotheses.
