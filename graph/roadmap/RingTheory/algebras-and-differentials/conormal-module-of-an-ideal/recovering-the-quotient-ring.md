# Quotienting out the conormal ideal recovers the original quotient

Let $R$ be a commutative ring with identity, let $I$ be an ideal, and put $J=\{x+I^2:x\in I\}$ in $R/I^2$. There is a ring isomorphism

$$ (R/I^2)/J\;\cong\;R/I $$

that sends the residue class of $r+I^2$ modulo $J$ to $r+I$. The ideal divided out in the second step is an ideal of $R/I^2$, not an ideal of $R$ considered without taking its image.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.149.3 (Tag 04ED)](https://stacks.math.columbia.edu/tag/04ED), for the thickening map $R/I^2\to R/I$; the pinned declaration gives the isomorphism after quotienting its source by the image ideal.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(1.6), pp. 3–4, for the quotient ring and its universal property.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.quotCotangent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L196 "Ideal.quotCotangent").
