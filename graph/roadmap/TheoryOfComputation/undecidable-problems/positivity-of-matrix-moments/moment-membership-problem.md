# Moments of a matrix and the moment membership problem

The moments of a square matrix over a ring are the traces of its powers, and the moment membership problem asks whether all of them lie in a fixed subset of the ring.

**Definition (De les Coves, Graf, Klingler and Netzer).** Let $\mathcal{R}$ be a [unital ring](../../../Algebra/rings-and-fields/ring-with-identity.md), not necessarily commutative, and $A \in \operatorname{Mat}_s(\mathcal{R})$ a square matrix of size $s$. The $n$-th *moment* of $A$, for $n \ge 0$, is $\mu_n(A) = \operatorname{tr}(A^n) \in \mathcal{R}$, where $A^0$ is the identity matrix, so that $\mu_0(A) = s \cdot 1$. For a fixed subset $\mathcal{P} \subseteq \mathcal{R}$ and a fixed size $s$, the *moment membership problem* asks, given $A \in \operatorname{Mat}_s(\mathcal{R})$, whether $\mu_n(A) \in \mathcal{P}$ for all $n \ge 0$.

For polynomial rings over $\mathbb{Z}$, $\mathcal{P}_{\mathrm{coeff}}$ is the set of polynomials all of whose coefficients are nonnegative. This applies to the commutative polynomial rings $\mathbb{Z}[x_1, \dots, x_d]$ and to the ring $\mathbb{Z}\langle z_1, \dots, z_d\rangle$ of noncommutative polynomials, the free unital ring on the noncommuting variables $z_1, \dots, z_d$, whose elements are the finite integer linear combinations of words in $z_1, \dots, z_d$, multiplied by concatenating words; the coefficients of a noncommutative polynomial are those of its words. These sets have pages of their own, for [commuting](nonneg-coeffs.md) and for [noncommuting](nonneg-coeffs-2.md) variables.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, "Positive moments forever: Undecidable and decidable cases", *Linear Algebra and its Applications* 722:255–275, 2025, doi:[10.1016/j.laa.2025.05.015](https://doi.org/10.1016/j.laa.2025.05.015); read as arXiv:2404.15053v2 ([arXiv](https://arxiv.org/abs/2404.15053v2)), whose numbering is used (one global counter): the moment membership problem of Section 2, Lemma 16, Theorems 20, 22 and 24 in Section 4, and the conclusion.
