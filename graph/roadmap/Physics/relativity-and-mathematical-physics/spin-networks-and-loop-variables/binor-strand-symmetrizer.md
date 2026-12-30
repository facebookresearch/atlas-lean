# Signed permutation definition of the binor strand symmetrizer

For a nonnegative integer $r$, let $S_r$ be the group of permutations of $\{1,\ldots,r\}$. For $\sigma\in S_r$, let $D_\sigma$ be the following monotone wiring from bottom position $j$ to top position $\sigma(j)$ for each $1\le j\le r$. Label the strands at the bottom from left to right by $1,\ldots,r$. For $k=1,\ldots,r$ in order, move the strand labeled $\sigma^{-1}(k)$ left by successive adjacent crossings until it occupies position $k$, without moving the strands already placed in positions $1,\ldots,k-1$. Draw these crossings at distinct increasing heights and use only through strands between crossings, with no cups or caps. Each crossing corrects one pair whose order is reversed relative to the prescribed top order, and every such pair must cross. Thus this wiring uses the minimum number $\ell(\sigma)$ of adjacent crossings. The diagram on a bundle labeled $r$ is the linear combination

$$
P_r=\frac{1}{r!}\sum_{\sigma\in S_r}(-1)^{\ell(\sigma)}D_\sigma.
$$

For $r=0$ the only term is the empty wiring. Under tensor evaluation, the coefficient sign cancels the signs from the crossings, so the map of $P_r$ is the ordinary average of the tensor-factor permutations.

## Depends on

- [Tensor evaluation of open and closed binor diagrams](binor-diagram-evaluation.md)

## Proof depends on

None.

## Sources

- S. A. Major, “A spin network primer,” American Journal of Physics 67 (1999), 972–980, doi:10.1119/1.19175, arXiv:gr-qc/9905020v2, §2.3, equation (6) and note 5, preprint p. 6.
