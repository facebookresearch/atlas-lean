# Radicals in finitely generated algebras over a field are intersections of maximal ideals

Let $k$ be a field, let $R$ be a finitely generated $k$-algebra and let $\mathfrak a \ne R$ be a proper ideal of $R$. Then the radical of $\mathfrak a$ is the intersection of the maximal ideals of $R$ that contain $\mathfrak a$:

$$
\sqrt{\mathfrak a} = \bigcap_{\mathfrak m \supseteq \mathfrak a} \mathfrak m,
$$

where $\mathfrak m$ runs through all maximal ideals of $R$ containing $\mathfrak a$.

## Depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Finitely generated algebra](../../algebras-and-differentials/finitely-generated-algebra.md)
- [Radical of an ideal](../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [Zariski's lemma](zariski-lemma.md)
- [For an integral extension R ⊆ S with S an integral domain, R is a field if and only if S is](../../integral-extensions/integral-extension-field-criterion.md)

## Remarks

- Altman and Kleiman call this statement the Hilbert Nullstellensatz. In their terminology a ring is a Jacobson ring when this equality holds for each of its ideals (see [Jacobson rings](../../commutative-rings/jacobson-rings/README.md)), and their [Generalized Hilbert Nullstellensatz for Jacobson rings](generalized-hilbert-nullstellensatz-for-jacobson-rings.md) proves that property for finitely generated algebras over any Jacobson ring.
- Milne states, as Corollary 2.18, the case where $R = k[X_1, \dots, X_n]$ is a polynomial ring over an algebraically closed field $k$, deducing it from the strong form, [Hilbert's Nullstellensatz](hilbert-nullstellensatz.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>: Theorem (15.7) (Hilbert Nullstellensatz), p. 90, with its proof on pp. 90–91; Jacobson rings, (15.20), p. 93; Theorem (15.26), p. 94.
- J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>: Corollary 2.18, p. 43.
