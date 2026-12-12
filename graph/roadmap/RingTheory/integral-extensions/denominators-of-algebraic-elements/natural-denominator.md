# The natural-number denominator in a commutative ring

Let $S$ be any commutative ring with identity and $x\in S$. Regard $S$ as an algebra over $\mathbb Z$ via its canonical unital map. The **natural-number denominator** of $x$ is

$$d_{\mathbb N}(x)=\left|d_{\mathbb Z}(x)\right|\in\mathbb N,$$

where $d_{\mathbb Z}(x)$ is the selected integer generator of the ideal of integers whose multiples of $x$ are integral over $\mathbb Z$. Taking its absolute value removes the sign choice. No characteristic-zero or algebraicity assumption is part of the definition.

## Sources

- Deepesh Singhal and Yuxin Lin, [*Primes in denominators of algebraic numbers*](https://arxiv.org/pdf/2211.13822v2), arXiv:2211.13822v2 (15 December 2022), §1, p. 1, notation following Question 1.1, and p. 4, contraction formula before Theorem 1.12: the conventional denominator of an algebraic number is the positive generator in the integers. The pinned definition assigns a nonnegative integer to every element of a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.natDenominator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Denominator.lean#L66 "Algebra.natDenominator").
