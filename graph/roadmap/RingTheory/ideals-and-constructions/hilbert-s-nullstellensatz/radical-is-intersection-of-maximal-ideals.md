# The radical of an ideal of a Jacobson ring is the intersection of the maximal ideals containing it

Let $R$ be a commutative Jacobson ring and let $\mathfrak a$ be an ideal of $R$. Then the radical of $\mathfrak a$ is the intersection of the maximal ideals of $R$ that contain $\mathfrak a$:

$$
\sqrt{\mathfrak a} = \bigcap_{\mathfrak m \supseteq \mathfrak a} \mathfrak m,
$$

where $\mathfrak m$ runs through all maximal ideals of $R$ containing $\mathfrak a$.

## Remarks

- The source's claims beyond the statement above. For Altman–Kleiman's terminology and the generalization of their Hilbert Nullstellensatz, see [Jacobson rings](../../commutative-rings/jacobson-rings/README.md) and [Generalized Hilbert Nullstellensatz for Jacobson rings](generalized-hilbert-nullstellensatz-for-jacobson-rings.md), (15.20), p. 93, and (15.26), p. 94.
- In the [radical–Jacobson equality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L98 "Ideal.radical_eq_jacobson"), no maximal ideal contains the unit ideal, so in that case the intersection is over an empty family and equals the whole ring. The case of a proper ideal in a finitely generated algebra over a field follows because every field is Jacobson and [a finite-type algebra over a Jacobson ring is Jacobson](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L681 "isJacobsonRing_of_finiteType").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>: Theorem (15.7) (Hilbert Nullstellensatz), p. 90, with its proof on pp. 90–91; Jacobson rings, (15.20), p. 93; Theorem (15.26), p. 94.
- J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>: Corollary 2.18, p. 43, for polynomial rings over an algebraically closed field (Notation, p. 6); Altman–Kleiman (15.7) gives the finite-type algebra result over an arbitrary field.
