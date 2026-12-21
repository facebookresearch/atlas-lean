# Mod-2 Steenrod squares

There exists a unique family of natural homomorphisms $\operatorname{Sq}^i \colon H^n(X, A; \mathbb{F}_2) \to H^{n+i}(X, A; \mathbb{F}_2)$ ($i \ge 0$, $n \ge 0$) on CW pairs satisfying $\operatorname{Sq}^0 = \mathrm{id}$, $\operatorname{Sq}^n(x) = x \smile x$ for $|x| = n$, $\operatorname{Sq}^i(x) = 0$ for $i > |x|$, the Cartan formula, and stability under connecting homomorphisms.

For every integer $i \ge 0$, there is a unique stable cohomology operation $\operatorname{Sq}^i$ of degree $i$ on singular cohomology with $\mathbb{F}_2$ coefficients for CW pairs $(X, A)$,

$$
\operatorname{Sq}^i \colon H^n(X, A; \mathbb{F}_2) \longrightarrow H^{n+i}(X, A; \mathbb{F}_2) \qquad (n \ge 0),
$$

uniquely characterized by the following axioms (Steenrod–Epstein, Chapter I):

1. **Naturality and stability:** $\operatorname{Sq}^i$ is a natural transformation commuting with the coboundary $\delta \colon H^n(A; \mathbb{F}_2) \to H^{n+1}(X, A; \mathbb{F}_2)$ (hence additive and commuting with suspension isomorphisms $\sigma \colon \widetilde{H}^n(X; \mathbb{F}_2) \xrightarrow{\sim} \widetilde{H}^{n+1}(\Sigma X; \mathbb{F}_2)$).
2. **Normalization:** $\operatorname{Sq}^0 = \mathrm{id}$.
3. **Top square and instability:** for every $x \in H^n(X, A; \mathbb{F}_2)$, $\operatorname{Sq}^n(x) = x \smile x$, and $\operatorname{Sq}^i(x) = 0$ whenever $i > n$.
4. **Cartan formula:** for all $x \in H^p(X, A; \mathbb{F}_2)$ and $y \in H^q(X, B; \mathbb{F}_2)$ with $(X; A, B)$ excisive, $\operatorname{Sq}^k(x \smile y) = \sum_{i+j=k} \operatorname{Sq}^i(x) \smile \operatorname{Sq}^j(y)$.

Moreover, these axioms force $\operatorname{Sq}^1$ to coincide with the mod-$2$ Bockstein homomorphism $\beta$ associated to $0 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 0$.

## Depends on

- [Axioms for a family of mod-2 squares](steenrod-square-axioms.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md)
- [Short exactness of coefficient cochains for projective chains](../../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-complex-coefficient-functor-2.md): the cochain sequence for the Bockstein.
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [The cup product](../../homology-cohomology/cup-product.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Proof depends on

- [Realization of the mod-2 square axioms by higher cup products](cup-i-squares.md): a family with the stated suspension and Bockstein identities.
- [Uniqueness from the mod-2 square axioms](steenrod-square-uniqueness.md): equality of any two such families.
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [Classification of unstable cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operations-classification.md)
- [The cup product](../../homology-cohomology/cup-product.md)
- [Eilenberg-Zilber theorem: the singular chain complex of X × Y is chain homotopy equivalent to C(X) ⊗ C(Y)](../../homology-cohomology/eilenberg-zilber-theorem.md)

## Sources

- N. E. Steenrod and D. B. A. Epstein, [*Cohomology Operations*](https://doi.org/10.1515/9781400881734), Annals of Mathematics Studies **50**, Princeton University Press, 1962, Chapter I, Sections 1–2, and Chapter VII.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.L, pp. 489–495.
