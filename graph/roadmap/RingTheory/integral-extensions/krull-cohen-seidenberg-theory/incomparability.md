# Incomparability for integral extensions

Let $R \subseteq R'$ be an integral extension of commutative rings with identity: $R$ is a subring of $R'$ containing its identity, and every element of $R'$ is a root of a monic polynomial with coefficients in $R$. Let $\mathfrak p$ be a prime ideal of $R$, and let $\mathfrak p' \subseteq \mathfrak q'$ be nested prime ideals of $R'$ that both lie over $\mathfrak p$, that is, $\mathfrak p' \cap R = \mathfrak q' \cap R = \mathfrak p$. Then $\mathfrak p' = \mathfrak q'$.

## Remarks

Mathlib's [Ideal.IsIntegral.under_lt_under](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingUp.lean#L238 "Ideal.IsIntegral.under_lt_under") states that in an integral algebra, strictly enlarging a prime ideal to any ideal strictly enlarges its contraction. Thus the nested primes in the statement cannot be distinct if their contractions agree. The formal result does not require the upper ideal to be prime or the structure map to be injective.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Theorem (14.3)(2), pp. 84–85. Its proof localizes at $R \setminus \mathfrak p$, using Exercise (11.24), p. 70, that a localization of an integral extension is integral, and Corollary (11.20)(2), p. 69, for the primes of a localization, and then applies Theorem (14.3)(1).
- The Stacks Project Authors, *The Stacks Project*, Lemma 10.36.20, Tag 00GT, https://stacks.math.columbia.edu/tag/00GT (version 58aa526; read 10 December 2026), which states that distinct primes with the same contraction are not nested for any integral ring map $R \to S$, injective or not.
