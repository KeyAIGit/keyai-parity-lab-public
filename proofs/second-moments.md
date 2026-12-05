# An exact second moment over two character groups

**Evidence.** Written proof. This identity gives a weighted average and a lower bound on a maximum. A pointwise upper bound for any selected coefficient would need an additional argument.

Let $A$ be a finite abelian group of order $n$, let $D\subseteq A$, let $p$ be prime, and let $V:D\to\mathbb F_p$ be any function. Write $\widehat A$ for the complex characters of $A$, and $\psi(t)=\exp(2\pi i t/p)$. For $\chi\in\widehat A$ and $a\in\mathbb F_p$, set

$$
S(a,\chi)=\sum_{P\in D}\chi(P)\psi(aV(P)),\qquad
W_\chi(x)=\sum_{\substack{P\in D\\V(P)=x}}\chi(P).
$$

The value $x=0$ remains in the definition of $W_\chi$. Then

$$
\sum_{a\ne0}|S(a,\chi)|^2=p\sum_{x\in\mathbb F_p}|W_\chi(x)|^2-|S(0,\chi)|^2 ,
$$

and summing also over $\chi$ gives

$$
\sum_{\chi\in\widehat A}\sum_{a\ne0}|S(a,\chi)|^2
=(p-1)n|D|.
$$

**Proof.** Grouping the defining sum by fibres gives $S(a,\chi)=\sum_x W_\chi(x)\psi(ax)$. Expand $|S(a,\chi)|^2$ as a double sum over $x,y$. On summing over all $a$, orthogonality of the additive characters gives $p$ for $x=y$ and zero otherwise. Subtracting the actual $a=0$ term proves the first identity.

For the second identity, hold $a$ fixed and expand in pairs $P,Q\in D$. The factor that depends on $\chi$ is $\chi(P-Q)$. Summing this factor over all complex characters gives $n$ when $P=Q$ and zero otherwise. On the diagonal the additive phase equals one. Thus $\sum_\chi |S(a,\chi)|^2=n|D|$ for each fixed $a$, including $a=0$. Summing over the $p-1$ nonzero values yields the claim. Here character orthogonality follows from the decomposition of a finite abelian group into cyclic factors and a geometric sum on each factor.

**Consequence.** The maximum of $|S(a,\chi)|$ over all pairs with $a\ne0$ is at least $\sqrt{|D|}$, because the mean of its square is exactly $|D|$. If $V$ is constant and $D=A$, the trivial character has modulus $n$ and every nontrivial character gives zero, illustrating how nonuniformly the mass can be distributed.
