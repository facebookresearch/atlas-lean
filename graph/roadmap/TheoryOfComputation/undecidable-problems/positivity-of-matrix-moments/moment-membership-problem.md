# The moment membership problem

Fix a unital ring $R$, a matrix size $s$, a subset $\mathcal P\subseteq R$ and an instance set $\mathcal D\subseteq\operatorname{Mat}_s(R)$. The **moment membership problem** asks, given $A\in\mathcal D$, whether

$$
\mu_n(A)\in\mathcal P\qquad\text{for every integer }n\ge 0,
$$

where $\mu_n(A)=\operatorname{tr}(A^n)$. A decision algorithm must halt on every input in $\mathcal D$ and answer yes exactly when all the moments belong to $\mathcal P$.

## Depends on

- [Moments of a square matrix over a ring](moments-of-a-square-matrix.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

No additional prerequisites.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §2, Problem 2 and the paragraph following it.
