# Integral closure commutes with localization

Let $A \to B$ be a homomorphism of commutative rings with identity, let $S \subseteq A$ be a multiplicative subset, so that $1 \in S$ and $st \in S$ whenever $s, t \in S$, and let $B' \subseteq B$ be the integral closure of $A$ in $B$, the subring of elements of $B$ that are roots of monic polynomials with coefficients in $A$, mapped to $B$. View $S^{-1}B'$ inside $S^{-1}B$ via the natural map, localizing both rings at the image of $S$. Inside $S^{-1}B$, the elements integral over $S^{-1}A$ form precisely the image of $S^{-1}B'$.

## Remarks

For compatible localizations of the base and target, Mathlib's [IsLocalization.integralClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integral.lean#L453 "IsLocalization.integralClosure") identifies the integral closure in the localized target as a localization of the original integral closure at the image of the denominator set. The two closures are compared by the natural map; injectivity of the map from the base to the target is not required.

## Sources

- The Stacks Project Authors, *The Stacks Project*, Lemma 10.36.11, Tag 0307, https://stacks.math.columbia.edu/tag/0307 (version 58aa526; read 10 December 2026); Definition 10.36.9, Tag 00GP, https://stacks.math.columbia.edu/tag/00GP, for the integral closure.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Exercise (11.32), p. 71, with its solution on p. 198, for the case of a domain $A$ inside its field of fractions $B$ with $0 \notin S$.
