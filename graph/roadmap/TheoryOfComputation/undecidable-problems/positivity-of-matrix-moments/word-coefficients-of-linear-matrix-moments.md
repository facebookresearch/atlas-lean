# Word coefficients of the moments of a linear matrix polynomial

Let $A_1,\ldots,A_d$ be $s\times s$ integer matrices and put $A=\sum_{k=1}^{d}z_k A_k$, where the letters $z_1,\ldots,z_d$ do not commute. For every $n\ge 1$, the $n$-th moment is the following element of the free polynomial ring $\mathbb Z\langle z_1,\ldots,z_d\rangle$:

$$
\mu_n(A)=\sum_{k_1,\ldots,k_n=1}^{d}
\operatorname{tr}(A_{k_1}\cdots A_{k_n})\,z_{k_1}\cdots z_{k_n}.
$$

Thus the coefficient of each length-$n$ word is the trace of the matrix product in that same order.

## Depends on

- [Moments of a square matrix over a ring](moments-of-a-square-matrix.md)

## Proof depends on

No additional prerequisites.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §4.2, displayed identity in the proof of Theorem 24.
