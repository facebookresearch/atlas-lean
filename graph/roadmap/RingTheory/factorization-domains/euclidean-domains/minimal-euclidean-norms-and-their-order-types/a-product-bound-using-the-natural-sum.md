# The minimal norm of a product bounds the Hessenberg sum

Let $R$ be a commutative integral domain admitting an ordinal-valued Euclidean norm, and let $\tau$ denote the pointwise least such norm on $R\setminus\{0\}$. For any nonzero $a,b\in R$,

$$\tau(a)\mathbin{\oplus}\tau(b)\leq\tau(ab).$$

Here $\oplus$ is the Hessenberg sum, also called the natural sum of ordinals. Write the two ordinals in Cantor normal form on the same decreasing list of powers of $\omega$, using zero coefficients for missing powers. For $\oplus$, add the two finite coefficients at each power and keep the powers in that order. The asserted bound concerns this sum, not just ordinary ordinal addition.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Ordinal-valued Euclidean norm](ordinal-valued-euclidean-norm.md)
- [The first-entry function on nonzero elements](division-stage-first-entry.md)
- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)
- [For ordinals, inclusion is membership or equality](../../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/ordinal-subset-iff-member-or-equal.md), for the order on norm values.
- [Cantor normal form in base $\omega$](../../../../SetTheory/ordinals/cantor-normal-form-to-an-ordinal-base/the-recursive-base-expansion-of-an-ordinal.md)

## Proof depends on

- [Ordinal division stages](ordinal-division-stages.md)
- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

The cited lemma is Lenstra’s product estimate for the minimal Euclidean norm. Conidis–Nielsen–Tombs identify the earlier proof and do not reproduce it; the construction of $\tau$ alone is not being cited as a proof of the estimate.

## Expansion

- The Hessenberg sum of ordinals in the coefficient convention of arXiv:1703.02631v2, §2, p. 2.
- The recursive characterization of this sum: for any ordinals $\alpha,\beta$, the ordinal $\alpha\oplus\beta$ is the least ordinal strictly greater than every $\alpha'\oplus\beta$ with $\alpha'<\alpha$ and every $\alpha\oplus\beta'$ with $\beta'<\beta$.

## Related results

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md)

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in the authors’ arXiv:1703.02631v2: §2, p. 2 for the Hessenberg sum; §3, Lemma 3.3, p. 3.
- H. W. Lenstra, Jr., *Lectures on Euclidean rings*, Proposition 3.4, as recalled in Conidis–Nielsen–Tombs, arXiv:1703.02631v2, Lemma 3.3 and the paragraph preceding it, p. 3.
- T. Jech, *Set Theory*, Theorem 2.26, as recalled for Cantor normal form by Conidis–Nielsen–Tombs, arXiv:1703.02631v2, §2, p. 2.
