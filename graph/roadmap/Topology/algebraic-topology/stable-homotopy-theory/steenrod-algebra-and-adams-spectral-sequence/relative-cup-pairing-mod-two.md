# Relative cup pairing for an excisive CW triad

Let $X$ be a CW complex and let $A,B$ be subcomplexes. Use singular cohomology with coefficients in $\mathbb F_2$. For integers $p,q\ge 0$, the **relative cup pairing** for an excisive triad $(X;A,B)$ has the form

$$
\smile : H^p(X,A)\times H^q(X,B)\longrightarrow H^{p+q}(X,A\cup B).
$$

Write $C_*(Y)$ for the integral singular chains of a space $Y$. Inside the cochains of $X$, use the complex

$$
D^* = \operatorname{Hom}_{\mathbb Z}\bigl(C_*(X)/(C_*(A)+C_*(B)),\mathbb F_2\bigr).
$$

The excision condition used for this pairing is that the inclusion $C^*(X,A\cup B)\to D^*$ induce an isomorphism $j^*:H^r(X,A\cup B)\to H^r(D^*)$ in each degree $r\ge 0$. This inclusion is dual to the quotient map from $C_*(X)/(C_*(A)+C_*(B))$ to $C_*(X)/C_*(A\cup B)$.

For $x\in H^p(X,A)$ and $y\in H^q(X,B)$ choose relative cocycles $a,b$ representing them. Use the ordinary cup cochain $a\smile b$ in $D^{p+q}$. A simplex contained in $A$ has front face in $A$, and one contained in $B$ has back face in $B$. Membership in $D^{p+q}$ does not require vanishing on a simplex in $A\cup B$ that lies in neither subspace separately. Define $x\smile y$ to be the unique class with

$$
j^*(x\smile y)=[a\smile b]\quad\text{in }H^{p+q}(D^*).
$$

When $A=B$ the target is relative to $A$ itself, including the absolute case $A=B=\varnothing$.

## Depends on

- [CW pairs](../../homotopy-theory/cw-subcomplex.md): the two subcomplexes of the same space.
- [Singular chains](../../homology-cohomology/singular-chain-complex-functor.md): the sum of the two subcomplexes of chains.
- [Relative singular chains](../../../not-yet-classified/relative-homology/relative-singular-chain-functor.md): the quotient by all chains of the union.
- [Contravariant Hom cochains](../../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/contravariant-hom-cochains-of-natural-index-chai/hom-cochain-complex-functor.md): precomposition with the quotient map.
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md): the input pairs and the pair with the union.
- [The cup product in singular cohomology](../../homology-cohomology/cup-product.md): the front and back faces and the coboundary rule.

## Proof depends on

None.

## Sources

- For the pairing in the square axioms: [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (Chapter I, Sections 1–2)][steenrodEpstein1962] (not read; unverified).
- For the chain quotient, comparison map and cochain formula: `AlgebraicTopology.RelativeCup.smallRelativeChains`, `AlgebraicTopology.RelativeCup.comparison` and `AlgebraicTopology.RelativeCup.cup_apply_simplex`.
