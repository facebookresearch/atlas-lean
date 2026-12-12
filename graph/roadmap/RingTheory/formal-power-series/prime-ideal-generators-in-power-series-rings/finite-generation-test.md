# Finite generation of a power series prime is detected by its constant coefficients

For a commutative ring $R$ with identity, let $P$ be a prime ideal of $R[[X]]$. Its constant coefficients form an ideal $c(P)$ of $R$, the image under $c(f)=f(0)$. Then $P$ is finitely generated as an ideal of $R[[X]]$ if and only if $c(P)$ is finitely generated as an ideal of $R$. This test includes both primes containing $X$ and primes not containing $X$; the coefficient ring is not assumed Noetherian.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Example (3.10), p. 12, for the constant-coefficient quotient.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.96.12, Tag 031D](https://stacks.math.columbia.edu/tag/031D), statement and proof, for finite generation from reduction over a complete ring; [Lemma 10.31.2, Tag 0306](https://stacks.math.columbia.edu/tag/0306) treats the Noetherian coefficient-ring case; the pinned criterion does not impose that hypothesis.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.fg_iff_of_isPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Ideal.lean#L181 "PowerSeries.fg_iff_of_isPrime").
