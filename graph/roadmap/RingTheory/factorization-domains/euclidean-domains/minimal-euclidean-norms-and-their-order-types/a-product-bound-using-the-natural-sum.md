# The minimal norm of a product bounds the Hessenberg sum

Let $R$ be a commutative integral domain admitting an ordinal-valued Euclidean norm, and let $\tau$ denote the pointwise least such norm on $R\setminus\{0\}$. For any nonzero $a,b\in R$,

$$\tau(a)\mathbin{\oplus}\tau(b)\leq\tau(ab).$$

Here $\oplus$ is the Hessenberg sum, also called the natural sum of ordinals. Write the two ordinals in Cantor normal form on the same decreasing list of powers of $\omega$, using zero coefficients for missing powers. For $\oplus$, add the two finite coefficients at each power and keep the powers in that order. The asserted bound concerns this sum, not just ordinary ordinal addition.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)
- [For ordinals, inclusion is membership or equality](../../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/ordinal-subset-iff-member-or-equal.md), for the order on norm values.

## Proof depends on

- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)

The cited lemma is Lenstra’s product estimate for the minimal Euclidean norm. Conidis–Nielsen–Tombs identify the earlier proof and do not reproduce it; the construction of $\tau$ alone is not being cited as a proof of the estimate.

## Expansion

Formalize Lemma 3.3 of arXiv:1703.02631v2 (§3, p. 3) using the Hessenberg sum of §2 (p. 2). Retain the inequality; do not replace it by an equality or assume it for arbitrary Euclidean functions.

## Related results

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md)

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in the authors’ arXiv:1703.02631v2: §2, p. 2 for the Hessenberg sum; §3, Lemma 3.3, p. 3.
- H. W. Lenstra, Jr., *Lectures on Euclidean rings*, Proposition 3.4, as recalled in Conidis–Nielsen–Tombs, arXiv:1703.02631v2, Lemma 3.3 and the paragraph preceding it, p. 3.
- T. Jech, *Set Theory*, Theorem 2.26, as recalled for Cantor normal form by Conidis–Nielsen–Tombs, arXiv:1703.02631v2, §2, p. 2.
