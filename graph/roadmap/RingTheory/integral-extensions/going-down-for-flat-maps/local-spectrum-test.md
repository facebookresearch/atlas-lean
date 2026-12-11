# A local spectrum test for going down

Let $f:R\to S$ be a unital map of commutative rings. For each prime $Q$ of $S$ write $q=f^{-1}(Q)$ and form the induced local map $R_q\to S_Q$. Assume that for every such $Q$ the map

$$
\operatorname{Spec}(S_Q)\longrightarrow\operatorname{Spec}(R_q)
$$

is surjective. Then $f$ satisfies going down. The surjectivity being tested is that of a map of prime spectra, not that of the underlying ring map.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HS](https://stacks.math.columbia.edu/tag/00HS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof, where surjectivity between the two local spectra supplies the desired prime in the flat case. The credited criterion assumes this surjectivity directly and does not assume flatness.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, first proof of Theorem (14.11), p. 86, for this local-spectrum argument in a flat algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.HasGoingDown.of_comap_localRingHom_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L135 "Algebra.HasGoingDown.of_comap_localRingHom_surjective").
