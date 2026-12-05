# Separating opposite triples on a Weierstrass curve

Work on a smooth short Weierstrass curve over a field of characteristic zero. Let O be the point at infinity. Take three affine points with distinct abscissas on a nonhorizontal line y=sx+t. Seek a rational function regular outside O which equals +1 on the three points and −1 on their negatives. **If the three ordinates are nonzero, the minimum pole order at O is exactly seven.** If an ordinate is zero, that point is its own negative and the two prescribed values conflict for every pole bound. [Formal equivalence, including the boundary case](../formal/KeyaiFormal/OrbitSeven/ExactSeven.lean)

## Why the odd part suffices

Set H(Q)=(F(Q)−F(−Q))/2. At a point where the two values are +1 and −1, H takes the value +1, and at its negative H takes the value −1. Negation fixes O. In the projective chart Y≠0 it sends the local parameter u=X/Y to −u. Thus if uᵈF extends to O, the same holds after reflection, subtraction and division by two. In particular H has pole order at most d whenever F does.

An odd function regular on the affine chart is yB(x). For nonzero B its pole order at O is 3+2 deg B. If the order is at most six, B is linear or constant. Then (sX+t)B(X)−1 has degree at most two and vanishes at all three abscissas. It vanishes identically. For s≠0 its value at −t/s is −1, a contradiction.

## Attaining seven

For each of the three points (xᵢ,yᵢ), prescribe B(xᵢ)=1/yᵢ. The abscissas are distinct, so interpolation over the base field gives a polynomial B of degree at most two. The function yB(x) now takes all six prescribed values. Its only possible pole is O, with order at most 3+2·2=7. Combined with the lower bound this gives the exact minimum. The argument works for any such triple of points and requires no torsion hypothesis. [Interpolation lemma](../formal/KeyaiFormal/OrbitSeven/QuadraticInterpolation.lean) · [Separator and pole bound](../formal/KeyaiFormal/OrbitSeven/QuadraticSeparator.lean)

## Relation to order seven

For a point P of order seven the points P, 2P, 4P sum to O. They lie on one line and have distinct abscissas. Their ordinates are nonzero since none is a point of order two. Their negatives form the other triple. On a nonhorizontal line the verified theorem for specified points gives the minimum seven. On a horizontal line y=t the function y/t attains order three, and a fibre of size three rules out smaller order. Both cases and the passage from a group point of order seven to the collinear triple are verified in Lean. The two ordinates of P and 2P determine which case occurs. [Triple from the group law](../formal/KeyaiFormal/OrbitSeven/TorsionTriple.lean) · [Exact minimum](../formal/KeyaiFormal/OrbitSeven/OrderSevenMinimum.lean) The two orbits have their own labels: P and 2P belong to the same triple.

Both line types occur in characteristic zero. On Y²=x³−15x²/4+2x+4 the point (0,−2) doubles successively to (4,4) and (2,1), on Y=3x/2−2. For a horizontal example take r²−r+1=0 and Y²=x(x+1)(x+r)+r²/4. The point (0,r/2) doubles to (−r,r/2) and then (−1,r/2). In each case the group law on the collinear triple gives 7P=O.

### Which marked subgroups give order three?

Over ℂ, suppose the triple is horizontal at ordinate h. Write x₀,x₁,x₂ for the abscissas in doubling order, and u=x₀−x₁, v=x₁−x₂, w=x₂−x₀. They are nonzero. On y²=x³+ax+b the cubic g(X)=X³+aX+b−h² has these three roots. The tangent at (x₀,h) passes through (x₁,−h), so 4h²=u g′(x₀)=−u²w. Cyclically, u²w=v²u=w²v. For z=v/u this gives w/u=z² and 1+z+z²=0. Since the abscissas sum to zero, the cyclic permutation sends xᵢ to zxᵢ: their successive differences scale by z, and the resulting common translation is zero. The roots are therefore x₀,zx₀,z²x₀, forcing a=0. The automorphism (x,y)↦(zx,y) acts as doubling on this subgroup.

Conversely, for y²=x³+b with b≠0 and either primitive cube root z, a point (x,y) with xy≠0 satisfies 2P=(zx,y) exactly when the tangent meets (zx,−y), or (1+3z)x³=−4b. This gives three abscissas and two nonzero ordinates over each. The six points have order seven since 8P=P. Once a point satisfies the doubling identity, all of its multiples do, so the six points give one subgroup. The other cube root yields a different subgroup. Thus on a complex curve with j=0 exactly two of its eight order-seven subgroups attain pole order three. Every other marked subgroup has minimum seven. Lean verifies that equal ordinates force a=0 and that every marked subgroup on a smooth short curve with nonzero j has minimum seven. The count is also kernel-checked over every algebraically closed field of characteristic zero. Lean counts the six solutions for each root, proves that they generate two distinct rotation-stable subgroups, and counts all eight cyclic subgroups from the group law. A degree bound from three doublings first gives at most 131 points killed by seven. Their number is a power of seven, larger than seven and smaller than 343, hence exactly 49. Each subgroup accounts for six of the 48 nonidentity points. [Theorem with all four counts](../formal/KeyaiFormal/OrbitSeven/GeometricCounts.lean) Novelty has not been established. [Nonzero j proof](../formal/KeyaiFormal/OrbitSeven/NonzeroJ.lean) For the related action on the modular parameter see [Hajouji, §3.2–3.2.1](https://arxiv.org/pdf/2303.09096v1#page=9).

### Which exceptional points are defined over the ground field?

Fix a characteristic-zero field K and a smooth short curve y²=x³+b. A primitive cube root z contributes exactly one exceptional subgroup generated by a K-point when c=−4b/(1+3z) is a cube in K and c+b is a square in K. Counting roots that pass both tests gives the exact number of such subgroups. In an ordered field the equation z²+z+1=0 has no root. Consequently every K-point of order seven has threshold seven over ℚ or ℝ, including on curves with j=0. Extending K preserves the answer for every point already defined over K. Further subgroups may acquire rational generators. [Formal statements](../formal/KeyaiFormal/OrbitSeven/FieldStatements.lean) · [Proof of the count](../formal/KeyaiFormal/OrbitSeven/RationalLines.lean)

Alessandrì and Paladino give the exceptional coordinates explicitly for CM elliptic curves over number fields. In §5, pp. 9–10, their coefficients δ₇=(12z+8)/7 and δ₈=−(12z+4)/7 equal −4/(1+3z) and −4/(1+3z²), respectively. Their proof of Theorem 5.1 identifies the two rotation-invariant lines. The additional assertion checked here identifies the *minimum pole order for the prescribed labels* on each line. Its novelty has not been established. [Alessandrì and Paladino, arXiv v2](https://arxiv.org/pdf/2106.04579v2#page=9)

### Moving the poles changes the minimum

For prime order q≥5 let A and B correspond to the two cosets of the index-two subgroup of (ℤ/qℤ)×. Put d=(q−1)/2. The sum of the indices in each coset is zero modulo q: multiplication by any nonidentity subgroup element fixes the sum. Thus the two effective divisors of the orbits, each of degree d, have equal sums on the elliptic curve. Their difference is principal by the elliptic-curve description of Pic⁰. A function with that divisor has degree d and takes 0 and ∞ on the orbits. A fractional linear change of its values gives +1 and −1; its pole can also be chosen away from the value at O. Each prescribed fibre contains d points, which proves minimality. In particular the free-pole minimum at q=7 is always three.

## Проверка по-русски

Для гладкой короткой кривой при j=0 над алгебраически замкнутым полем характеристики ноль Lean проверил полный подсчёт. Всего подгрупп порядка 7 восемь. На двух из них минимум равен 3, на шести он равен 7. Функция принимает +1 на P, 2P, 4P и −1 на их противоположных, а полюс разрешён только в O. [Проверенная формулировка](../formal/KeyaiFormal/OrbitSeven/CountStatements.lean)

На наклонной прямой минимум равен **ровно 7**, если у трёх точек различные абсциссы и все три ординаты ненулевые. Значения +1 на точках и −1 на противоположных достигаются функцией yB(x): достаточно взять многочлен степени до двух, для которого B(xᵢ)=1/yᵢ. Нижняя граница действует для любой функции, регулярной вне O. Если yᵢ=0, противоположная точка совпадает с исходной, и разделение невозможно при любом порядке полюса. Обе стороны этого утверждения проверены в Lean.

[Exact statements](../formal/KeyaiFormal/OrbitSeven/Statements.lean) · [Proof of the projection and lower bound](../formal/KeyaiFormal/OrbitSeven/OddProjection.lean) · [Repository verification commands](../README.md#recheck-the-proofs)
