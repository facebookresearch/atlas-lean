# The support of a strictly truncated Hahn series

Let $\Gamma$ be a partially ordered set in which the strict comparison $i<c$ is decidable, and let $A$ be a set with a distinguished zero. A Hahn series $x$ has coefficients $x_i\in A$ and partially well-ordered support $\{i\mid x_i\ne0\}$.

Fix $c\in\Gamma$. If $T_c$ keeps the coefficients strictly below $c$ and zeros all others, then

$$\operatorname{supp}(T_c x)=\{i\in\operatorname{supp}(x)\mid i<c\}.$$

This is an equality of sets: a retained exponent occurs precisely when its original coefficient was nonzero. There is no finite-support hypothesis.

## Sources

- Lou van den Dries, [*Truncation Structures*](https://arxiv.org/pdf/2512.22640v1), arXiv:2512.22640v1 (27 December 2025), §2, the identification of support for the Hahn space and Lemma 2.2(i), p. 3, for the strict support restriction in the linearly ordered, field-coefficient setting. The pinned theorem also covers a partial order and a coefficient set with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.support_truncLT](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L582 "HahnSeries.support_truncLT").
