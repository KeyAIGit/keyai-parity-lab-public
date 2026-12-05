# Transferring correlation bounds by finite Fourier inversion

**Evidence.** Written mathematical proof. Statements with assumed exponential-sum estimates are conditional on those estimates.

Let $C_n=\mathbb Z/n\mathbb Z$, with $n\ge1$, and use $e_n(u)=\exp(2\pi i u/n)$. Write

$$
\widehat T(a)=\frac1n\sum_{x\in C_n}T(x)e_n(-ax),\qquad
L(T)=\sum_{a\in C_n}|\widehat T(a)|.
$$

The finite geometric series gives $\sum_a e_n(a(x-y))=n$ if $x=y$, and zero otherwise. Consequently $T(x)=\sum_a\widehat T(a)e_n(ax)$.

## A bound on each character

Suppose $D\subseteq C_n$ and $F:D\to\mathbb C$ satisfy $\big|\sum_{x\in D}F(x)e_n(ax)\big|\le B$ for every $a$, including zero. Then
$$
\left|\sum_{x\in D}F(x)T(x)\right|\le B\,L(T).
$$

**Proof.** Substitute the inversion formula for $T$, exchange the finite sums, and bound each of the inner sums by $B$. Taking absolute values gives precisely the expression above. In particular the statement permits the domain with the identity removed.

## A separate constant term in a composed function

Let $m\ge1$, $V:D\to C_m$, and $b:C_m\to\mathbb C$. Suppose that for every nonzero $j\in C_m$ and every $a\in C_n$ we have

$$
\left|\sum_{x\in D}e_m(jV(x))e_n(ax)\right|\le B.
$$

Then
$$
\left|\sum_{x\in D}b(V(x))T(x)\right|
\le |\widehat b(0)|\,\left|\sum_{x\in D}T(x)\right|
+B\,\bigg(\sum_{j\ne0}|\widehat b(j)|\bigg)L(T).
$$

**Proof.** Expand $b$ in characters of $C_m$. The zero-frequency term equals $\widehat b(0)\sum_D T$. For each other term apply the first result with $F(x)=e_m(jV(x))$, then apply the triangle inequality. For constant $b$, all nonzero frequencies vanish and the first term gives equality. The hypothesis on $B$ concerns the specified map $V$ and must be supplied separately.

## Canonically alternating signs on an odd cycle

For odd $n\ge3$ set $\sigma(x)=(-1)^x$ on the representatives $0,\dots,n-1$. Then
$$
\widehat\sigma(a)=\frac{2}{n(1+e_n(-a))},\qquad \widehat\sigma(0)=\frac1n .
$$

**Proof.** The defining sum is geometric with ratio $-e_n(-a)$. Its $n$th power is $-1$, so the ratio differs from $1$ and the sum before normalization is $2/(1+e_n(-a))$. Thus the value at zero records the single surplus positive label on the full odd cycle. Removing the zero input before summation changes that count.
