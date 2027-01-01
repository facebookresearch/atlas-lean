# Milnor–Wolf exponential growth dichotomy for solvable groups

Every finitely generated solvable group that is not virtually nilpotent contains a free subsemigroup of rank $2$ and therefore has exponential growth; combined with polynomial growth for virtually nilpotent groups, no finitely generated solvable group has intermediate growth.

**Theorem (Milnor; Wolf; Rosenblatt).** Let $G$ be a finitely generated solvable group.

1. If $G$ is virtually nilpotent, then $G$ has polynomial growth.
2. If $G$ is not virtually nilpotent, then $G$ contains two elements $x, y \in G$ generating a **free subsemigroup** of rank $2$ (isomorphic to the free semigroup on two generators), and therefore $G$ has exponential growth.

In particular, a finitely generated solvable group has either polynomial growth or exponential growth; intermediate growth cannot occur. Since a solvable group never contains a non-abelian free *subgroup*, exponential growth here arises from a free *subsemigroup* (as in the Baumslag–Solitar group $\mathrm{BS}(1, 2) = \langle a, t \mid t a t^{-1} = a^2 \rangle$).

**Proof outline.** For polycyclic groups, Wolf passes to a finite-index torsion-free nilpotent-by-abelian subgroup and analyzes the conjugation action of an infinite-order element on a free abelian quotient; if no power of the action is unipotent, then by Kronecker's theorem it has an eigenvalue of modulus distinct from $1$, which yields a free subsemigroup. If instead every such action has a unipotent power, then a subgroup of finite index is nilpotent. For non-polycyclic finitely generated solvable groups, Milnor's lemma produces an infinitely generated subgroup $H$ normalized by an element $t$, that is, $t H t^{-1} = H$, such that $H$ and $t$ together generate a finitely generated subgroup, from which Milnor (for exponential growth) and Rosenblatt (for the free subsemigroup) construct a rank-$2$ free subsemigroup inside $G$.

## Depends on

- [Solvable group](../../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [A finitely generated solvable group has polynomial growth exactly when it is virtually nilpotent](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/growth-of-solvable-groups.md)
- [Groups of exponential growth](../../branch-and-thompson-groups/amenability-and-growth-of-branch-groups/has-exponential-growth.md)

## Proof depends on

- [A finitely generated solvable group has polynomial growth exactly when it is virtually nilpotent](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/growth-of-solvable-groups.md)
- [Virtually nilpotent groups have polynomial growth](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/has-polynomial-growth-of-virtually-nilpo.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Sources

- John Milnor, *Growth of finitely generated solvable groups*, Journal of Differential Geometry 2 (1968), 447–449, [DOI 10.4310/jdg/1214428659](https://doi.org/10.4310/jdg/1214428659).
- Joseph A. Wolf, *Growth of finitely generated solvable groups and curvature of Riemannian manifolds*, Journal of Differential Geometry 2 (1968), 421–446, [DOI 10.4310/jdg/1214428658](https://doi.org/10.4310/jdg/1214428658).
- Joseph Max Rosenblatt, *Invariant measures and growth conditions*, Transactions of the American Mathematical Society 193 (1974), 33–53, [DOI 10.1090/S0002-9947-1974-0342955-9](https://doi.org/10.1090/S0002-9947-1974-0342955-9).
