# Separating opposite triples on a Weierstrass curve

Work on a smooth short Weierstrass curve over a field of characteristic zero. Let O be the point at infinity. Let three affine points with distinct abscissas lie on y=sx+t. Suppose an affine-regular rational function F takes the value +1 at each of them and −1 at each of their negatives. **If s is nonzero, F must have a pole at O of order at least seven.** This is a lower bound for every such F.

## Why the odd part suffices

Set H(Q)=(F(Q)−F(−Q))/2. At a point where the two values are +1 and −1, H takes the value +1, and at its negative H takes the value −1. Negation fixes O. In the projective chart Y≠0 it sends the local parameter u=X/Y to −u. Thus if uᵈF extends to O, the same holds after reflection, subtraction and division by two. In particular H has pole order at most d whenever F does.

An odd function regular on the affine chart is yB(x). For nonzero B its pole order at O is 3+2 deg B. If the order is at most six, B is linear or constant. Then (sX+t)B(X)−1 has degree at most two and vanishes at all three abscissas. It vanishes identically. For s≠0 its value at −t/s is −1, a contradiction.

The restriction on the pole is essential. A function with additional poles at finite points lies outside this statement.

## Relation to order seven

For a point P of order seven the points P, 2P, 4P sum to O. They lie on one line and have distinct abscissas. Their negatives form the other triple. On a nonhorizontal line the lower bound is sharp: a quadratic B can interpolate the reciprocals of the three nonzero ordinates. On a horizontal line y=t the function y/t attains order three, and a fibre of size three rules out smaller order. These orbit and attainment arguments are given here in writing. The audited Lean theorem covers separation on three specified pairs of points, including the reduction from an arbitrary separator. The two orbits have their own labels: P and 2P belong to the same triple.

Both line types occur in characteristic zero. On Y²=x³−15x²/4+2x+4 the point (0,−2) doubles successively to (4,4) and (2,1), on Y=3x/2−2. For a horizontal example take r²−r+1=0 and Y²=x(x+1)(x+r)+r²/4. The point (0,r/2) doubles to (−r,r/2) and then (−1,r/2). In each case the group law on the collinear triple gives 7P=O.

### Which marked subgroups give order three?

Over ℂ, suppose the triple is horizontal at ordinate h. Write x₀,x₁,x₂ for the abscissas in doubling order, and u=x₀−x₁, v=x₁−x₂, w=x₂−x₀. They are nonzero. On y²=x³+ax+b the cubic g(X)=X³+aX+b−h² has these three roots. The tangent at (x₀,h) passes through (x₁,−h), so 4h²=u g′(x₀)=−u²w. Cyclically, u²w=v²u=w²v. For z=v/u this gives w/u=z² and 1+z+z²=0. Since the abscissas sum to zero, the cyclic permutation sends xᵢ to zxᵢ: their successive differences scale by z, and the resulting common translation is zero. The roots are therefore x₀,zx₀,z²x₀, forcing a=0. The automorphism (x,y)↦(zx,y) acts as doubling on this subgroup.

Conversely, for y²=x³+b with b≠0 and either primitive cube root z, a point (x,y) with xy≠0 satisfies 2P=(zx,y) exactly when the tangent meets (zx,−y), or (1+3z)x³=−4b. This gives three abscissas and two nonzero ordinates over each. The six points have order seven since 8P=P. Once a point satisfies the doubling identity, all of its multiples do, so the six points give one subgroup. The other cube root yields a different subgroup. Thus on a complex curve with j=0 exactly two of its eight order-seven subgroups attain pole order three. Every other marked subgroup has minimum seven. This classification has a written proof here; its novelty has not been established. For the related action on the modular parameter see [Hajouji, §3.2–3.2.1](https://arxiv.org/pdf/2303.09096v1#page=9).

### Moving the poles changes the minimum

For prime order q≥5 let A and B correspond to the two cosets of the index-two subgroup of (ℤ/qℤ)×. Put d=(q−1)/2. The sum of the indices in each coset is zero modulo q: multiplication by any nonidentity subgroup element fixes the sum. Thus the two effective divisors of the orbits, each of degree d, have equal sums on the elliptic curve. Their difference is principal by the elliptic-curve description of Pic⁰. A function with that divisor has degree d and takes 0 and ∞ on the orbits. A fractional linear change of its values gives +1 and −1; its pole can also be chosen away from the value at O. Each prescribed fibre contains d points, which proves minimality. In particular the free-pole minimum at q=7 is always three.

## Проверка по-русски

На наклонной прямой разделяющей функции требуется полюс порядка не менее 7 в O. Предположение о нечётности самой функции снято. Из неё можно выделить нечётную часть: заданные значения +1 и −1 сохраняются на каждой паре противоположных точек, а порядок полюса не увеличивается. Утверждение касается функций, регулярных на всей аффинной части кривой.

[Exact statements](../formal/KeyaiFormal/OrbitSeven/Statements.lean) · [Proof of the projection and lower bound](../formal/KeyaiFormal/OrbitSeven/OddProjection.lean) · [Repository verification commands](../README.md#recheck-the-proofs)
