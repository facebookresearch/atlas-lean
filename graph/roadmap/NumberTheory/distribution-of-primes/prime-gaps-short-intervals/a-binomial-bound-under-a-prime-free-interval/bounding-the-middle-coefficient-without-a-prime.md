# Bounding the middle coefficient without a prime in the upper half

Let $n$ be a natural number greater than $2$. Suppose every prime greater than $n$ is greater than $2n$. Then

$$\binom{2n}{n}\le (2n)^{\lfloor\sqrt{2n}\rfloor}\,4^{\lfloor 2n/3\rfloor}.$$

Bertrand’s postulate guarantees a prime in $(n,2n]$, so the hypothesis is impossible and the conditional bound holds vacuously. It is the upper estimate used for a contradiction in the proof of the postulate.

Source: Mathlib, [Bertrand, line 166](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean#L166 "centralBinom_le_of_no_bertrand_prime").
