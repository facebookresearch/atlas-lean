# Addition in exponential coordinates for a commutative unipotent group

Let $k$ be a field of characteristic zero and let $G$ be a closed
subgroup scheme of the upper unitriangular group $U_n$ over $k$,
where $n\geq 1$. Write $\mathfrak g=\operatorname{Lie}(G)$ for the
tangent Lie algebra at the identity. For a commutative $k$-algebra $R$,
write $\mathfrak g_R=R\otimes_k\mathfrak g$ and use the polynomial
exponential $\exp_R:\mathfrak g_R\to G(R)$. The Lie bracket in these
matrix coordinates is $[X,Y]=XY-YX$.

For every such $R$ and all $X,Y\in\mathfrak g_R$ with $[X,Y]=0$,

$$
\exp_R(X+Y)=\exp_R(X)\exp_R(Y).
$$

If $G$ is commutative as a group scheme, this identity holds for every
pair over every $R$. In that case the exponential is an isomorphism of
algebraic groups from the additive group $\mathfrak g_a$ of the Lie
algebra to $G$, with inverse the polynomial logarithm.

## Depends on

- [Polynomial exponential coordinates on a unipotent subgroup](polynomial-exponential-coordinates-on-a-unipotent-subgroup.md)
- [Lie algebra](../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Group schemes over a base](../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)

## Proof depends on

- [Tangent space at the identity of a group scheme](../../AlgebraicGeometry/abelian-varieties/flatness-and-etaleness-criteria-steps/tangent-space-at-the-identity.md): use two independent infinitesimal parameters.
- [Yoneda lemma, covariant form](../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md)

## Expansion

Distinguish commutation of a particular pair from commutativity of the
group scheme. In testing the latter on infinitesimal points, retain the
mixed term even though each parameter has square zero.

## Sources

The group-law conclusion in these coordinates is derived here. The
reference gives context for the commuting-pair formula and the
commutative case.

- J. S. Milne, *Algebraic Groups* (version 2.00, 20 December 2015), <https://www.jmilne.org/math/CourseNotes/iAG200.pdf>: §15.c, (104), p. 258 (not read; unverified), and Proposition 15.31, pp. 258–259 (not read; unverified).
