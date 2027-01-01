# Butterfly permutations and their palindromes

Write $X_d=\{0,1\}^d$ and $N=2^d$. A butterfly $B_0$ is the identity. For $d>0$, apply independent copies of $B_{d-1}$ inside the two first-bit fibers of $X_d$, then independently keep or swap each pair of words with the same tail. The switches are independent fair bits, also independent of the child butterflies. For a second independent butterfly $\widetilde B_d$, the palindrome is $P_d=B_d\widetilde B_d^{-1}$, with the right factor applied first.

For a Young diagram $\mu$ of size $N$, use its tabloid Hilbert Specht action $\rho_\mu$ transported by an arbitrary bijection from $X_d$ to the cells of $\mu$. Write $D$ for its dimension and $k=N-\mu_1$. Write $D_{\rm tail}$ for the degree of the diagram obtained by deleting the first row. The single-butterfly Fourier operator $T$ is $\mathbb E\rho_\mu(B_d)$ or $\mathbb E\rho_\mu(B_d^{-1})$, depending on orientation; the palindrome operator $K$ is $\mathbb E\rho_\mu(P_d)$. Use operator norms and unnormalized traces (real parts for the positive operators). Set $L(N,k)=k(1+\log(N/k))$ for $k>0$, and $L(N,0)=0$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Tabloid Specht modules and all-copy subgroups on occupied boards](occupied-board-specht-model.md)

## Sources

- [Pinned butterfly and switch model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L11-L44), [butterfly Fourier operator and orientation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L242-L252), [palindrome and its Specht average](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L596-L605).
- [Routing densities and representation contraction for Thorp sweeps](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Routing-densities-and-representation-contraction-for-Thorp-sweeps-September-26-2026/paper.pdf) (unrefereed manuscript); the [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope) identifies the nine earlier statements used here.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
