# Bounding the middle coefficient without a prime in the upper half

Let $n$ be a natural number greater than $2$. Suppose every prime greater than $n$ is greater than $2n$. Then

$$\binom{2n}{n}\le (2n)^{\lfloor\sqrt{2n}\rfloor}\,4^{\lfloor 2n/3\rfloor}.$$

Source: Mathlib, [Bertrand, line 166](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean#L166 "centralBinom_le_of_no_bertrand_prime").
