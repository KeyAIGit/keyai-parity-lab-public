# Endpoint signs on walks

Assign a sign $s(v)\in\{-1,1\}$ to each vertex. Give an edge from $u$ to $v$ the weight $s(u)s(v)$. The product of the edge weights on any walk from $a$ to $b$ is $s(a)s(b)$. In particular every closed walk has weight one. Repeated vertices and repeated edges are allowed.

**Proof.** In a walk $v_0,\ldots,v_m$ with $m\ge1$, each internal *occurrence* of a vertex contributes its sign twice. Its contribution is one. The surviving factors are $s(v_0)$ and $s(v_m)$. For a closed walk these signs agree. A walk of length zero has empty product one as well.

**Why different transformation rules matter.** Suppose that a set of transformations acts on an input space, that $f$ takes values in a field, and that

$$
  f(t x)=u(t) f(x)=v(t) f(x)
$$

for every input $x$ and transformation $t$. If $u(t_0)\ne v(t_0)$ for some $t_0$, then $f$ vanishes everywhere. Subtract the two equations at $t_0$ to obtain $(u(t_0)-v(t_0))f(x)=0$. The first factor is nonzero. In the special case of two distinct sign characters this distinguishes their transformation rules over fields of characteristic different from two. The rule for a concrete function still requires its own proof.

The [Lean source](../formal/KeyaiFormal/SignWeights.lean) formalizes the positive-length walk identity, its closed-walk consequence, and the field-valued transformation statement. Its list argument contains the intermediate vertices. This is a new formalization for this edition of an elementary observation in the lab’s earlier sign-symmetry notes. No novelty is claimed.
