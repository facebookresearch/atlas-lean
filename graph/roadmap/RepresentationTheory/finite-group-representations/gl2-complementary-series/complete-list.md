# Counting the complete list of irreducibles of finite GL₂

Let $F=\mathbb F_q$ with $q$ odd. Up to isomorphism, the irreducible complex representations of $G=\mathrm{GL}_2(F)$ consist of the following families. Write $V_{\lambda,\mu}$ for induction from the upper triangular subgroup using $\lambda$ on the first diagonal entry and $\mu$ on the second, where $\lambda,\mu:F^\times\to\mathbb C^\times$ are homomorphisms.

| Family | Number of classes | Dimension |
| --- | ---: | ---: |
| Determinant characters $\mu\circ\det$ | $q-1$ | $1$ |
| The other constituent $W_\mu$ of $V_{\mu,\mu}$ besides $\mu\circ\det$ | $q-1$ | $q$ |
| $V_{\lambda,\mu}$ for unequal characters, indexed by unordered pairs | $(q-1)(q-2)/2$ | $q+1$ |
| Representations with class $X_\nu$ for two-element Frobenius orbits of homomorphisms $\mathbb F_{q^2}^\times\to\mathbb C^\times$ | $q(q-1)/2$ | $q-1$ |

There are $q^2-1$ isomorphism classes in total.

## Depends on

- [The virtual representation for the complementary series](complementary-virtual-class.md)
- [The quadratic torus in finite GL₂ of odd characteristic](quadratic-torus.md)
- [Borel subgroup of `GL(2)`](../../../NumberTheory/modular-forms-q-series/modular-forms/automorphic-forms-on-adelic-gl/induced-section/borel-subgroup.md)
- [First diagonal character of the Borel subgroup](../../../NumberTheory/modular-forms-q-series/modular-forms/automorphic-forms-on-adelic-gl/induced-section/borel-diag-fst.md)
- [Second diagonal character of the Borel subgroup](../../../NumberTheory/modular-forms-q-series/modular-forms/automorphic-forms-on-adelic-gl/induced-section/borel-diag-snd.md)
- [The one-dimensional representation of a character](../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Number of irreducible characters](../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md)
- [Irreducible realization of the complementary-series virtual class](irreducible-realization.md)

## Expansion

Missing statement prerequisites: the Borel induction indexed by two diagonal characters and its decomposition for a repeated character. Missing proof prerequisites: the determinant-character classification, the degree and irreducibility in the unequal-parameter case, the isomorphism criteria in both cases, and the conjugacy-class count.

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, §5.25.2, p. 138; §5.25.3, Theorem 5.25.2, p. 139; §5.25.4, p. 144. (not read; unverified)
- A. Prasad, [*Representations of $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{SL}_2(\mathbb F_q)$, and some remarks about $\mathrm{GL}_n(\mathbb F_q)$*](https://arxiv.org/pdf/0712.4051v1), arXiv:0712.4051v1, §2.3, p. 11 (counts by principal-series degree), and §3.4, p. 27 (remaining count and degree).
