# Dimension-scale bounds for the inverse Gram coefficients

Let $d,m\in\mathbb N$ with $d\ge16$, put $p=\lfloor d/8\rfloor\in\mathbb N$, and assume $1\le m\le p$. Fix $\beta\in\mathbb R$ with $(d-1)/2\le\beta\le d/2$. Set $J_j=1+3^j2^\beta m/(\beta-j-m)$. There is a universal real $C\ge1$ such that for every natural $j$ with $0\le j\le p-2$,

$$
\frac d4+\frac32\le\frac{d-1}{2}-2p+2\le\beta-j-m,
\qquad J_j\le C^d.
$$

With the same $C$, for all real $H,R>0$ the bound on the right of the inverse Gram-volume estimate satisfies

$$
H^pR^{\beta p-m(p-1)}\prod_{j=0}^{p-2}J_j
\le C^{d(p-1)}H^pR^{\beta p-m(p-1)}.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

None.

## Sources

- [Bounds `specialized_J_bound` and `specialized_gram_product_bound` (the proof uses $C=7$)](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L524-L583)
- [The dimension-scale clause in the selected formulation](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L620-L628)
- [Corollary B.1, p. 30, for the dimension-scale regime](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=30) (accompanying preprint, 27 September 2026).
