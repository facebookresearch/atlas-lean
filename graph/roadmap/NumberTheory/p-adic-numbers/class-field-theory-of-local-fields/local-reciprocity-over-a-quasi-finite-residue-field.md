# Local reciprocity over a quasi-finite residue field

Let $K$ be a complete discretely valued field with quasi-finite residue field $k$: the field $k$ is perfect and its absolute Galois group is topologically isomorphic to $\widehat{\mathbb Z}$. Fix a topological generator of that group. Write $K^{\mathrm{ab}}$ for the maximal abelian extension in a separable closure of $K$.

There is a local norm-residue homomorphism $K^\times\to\operatorname{Gal}(K^{\mathrm{ab}}/K)$ associated to the chosen generator. For each finite abelian extension $L/K$ in $K^{\mathrm{ab}}$, its composite $\omega_{L/K}$ with restriction to $L$ induces an isomorphism

$$
K^\times/N_{L/K}(L^\times)\xrightarrow{\ \sim\ }\operatorname{Gal}(L/K),
$$

where $N_{L/K}$ is the field norm.

## Depends on

- [Discrete valuation rings](../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md), for the valuation ring of $K$
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for the residue field $k$
- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md), for quasi-finiteness of $k$
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md), for the field norm $N_{L/K}$

## Proof depends on

- [Cup products for profinite groups](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md), for the pairing with characters in the norm-residue construction
- The identification of the Brauer group of $K$ with the character group of the absolute Galois group of $k$, and the local norm theorem for finite abelian extensions in this setting.

## Expansion

- Construct the invariant using the residue field character group and evaluation at the chosen generator. Use the cup-product pairing to define the local symbol and check compatibility with restriction.
- For each finite abelian extension establish surjectivity of the symbol and identify its kernel with the norm subgroup, without assuming the residue field finite.

## Sources

- D. S. Rim and G. Whaples, [*Global Norm-Residue Map over Quasi-Finite Field*](https://doi.org/10.1017/S0027763000012071), Nagoya Mathematical Journal 27 (1966), p. 323, opening paragraph, for quasi-finiteness and §1, pp. 323–324, for the choice of generator, local invariant, norm-residue map and finite quotient isomorphism.
