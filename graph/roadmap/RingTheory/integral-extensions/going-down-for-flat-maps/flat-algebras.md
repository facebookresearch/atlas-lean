# Flat ring maps satisfy going down

Suppose $f:R\to S$ is a unital map of commutative rings and $S$, as an $R$-module via $f$, is flat. Then $f$ satisfies going down. More explicitly, for every prime $Q$ upstairs and every prime $p$ strictly contained in its contraction, a prime contained in $Q$ contracts to $p$. The flatness assumption is not faithful flatness, and the starting prime upstairs is part of the data.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HS](https://stacks.math.columbia.edu/tag/00HS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the going-down assertion for a flat map.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 11.20, p. 49.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (14.11), p. 86, stated for strictly nested primes in the base.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.HasGoingDown.of_flat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L153 "Algebra.HasGoingDown.of_flat").
