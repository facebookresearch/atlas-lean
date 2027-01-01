# Right-iterated restricted wreath product

For groups $A_1, \ldots, A_k$ with $k \ge 2$, the *right-iterated restricted wreath product* $\mathrm{IWP}_R(A_k, \ldots, A_1)$ is built by induction on $k$ from the [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md) $B \wr A = \big(\bigoplus_{a \in A} B\big) \rtimes A$:

$$
\mathrm{IWP}_R(A_2, A_1) = A_2 \wr A_1,
\qquad
\mathrm{IWP}_R(A_k, \ldots, A_1) = A_k \wr \mathrm{IWP}_R(A_{k-1}, \ldots, A_1) \quad (k \ge 3).
$$

For example, $\mathrm{IWP}_R(A_3, A_2, A_1) = A_3 \wr (A_2 \wr A_1)$.

## Depends on

- [Group](../../group-basics/group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)

## Proof depends on

None.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §4.3, the definition before Theorem 4.3, p. 13.
