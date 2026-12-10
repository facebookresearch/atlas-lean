# Radicals in finitely generated algebras over a field are intersections of maximal ideals

Let $k$ be a field, let $R$ be a finitely generated $k$-algebra and let $\mathfrak a \ne R$ be a proper ideal of $R$. Then the radical of $\mathfrak a$ is the intersection of the maximal ideals of $R$ that contain $\mathfrak a$:

$$
\sqrt{\mathfrak a} = \bigcap_{\mathfrak m \supseteq \mathfrak a} \mathfrak m,
$$

where $\mathfrak m$ runs through all maximal ideals of $R$ containing $\mathfrak a$.

## Remarks

- The source's claims beyond the statement above. For Altman–Kleiman's terminology and the generalization of their Hilbert Nullstellensatz, see [Jacobson rings](../../commutative-rings/jacobson-rings/README.md) and [Generalized Hilbert Nullstellensatz for Jacobson rings](generalized-hilbert-nullstellensatz-for-jacobson-rings.md), (15.20), p. 93, and (15.26), p. 94.
- Milne, Corollary 2.18, p. 43: “The radical of an ideal in $k[X_1, \ldots, X_n]$ is equal to the intersection of the maximal ideals containing it.” Here $k$ is algebraically closed (Notation, p. 5); see [Hilbert's Nullstellensatz](hilbert-nullstellensatz.md).
- The [radical–Jacobson equality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L98 "Ideal.radical_eq_jacobson") holds for every ideal of a commutative Jacobson ring, without properness. Its right-hand side is the intersection of the maximal ideals containing the given ideal. A [finite-type algebra over a Jacobson ring is Jacobson](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L681 "isJacobsonRing_of_finiteType"), and every field is Jacobson.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>: Theorem (15.7) (Hilbert Nullstellensatz), p. 90, with its proof on pp. 90–91; Jacobson rings, (15.20), p. 93; Theorem (15.26), p. 94.
- J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>: Corollary 2.18, p. 43.
