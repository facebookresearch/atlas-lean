# Survival probability through moving targets for changing kernels

On a finite nonempty
state space of size $N$ with decidable equality, take any sequence of doubly stochastic real
row kernels $P_i$, any target sets $B_i$ (empty and full allowed), and contraction bounds
$0\le λ_i\le1$ on centered real observables. Start uniformly at time zero. The probability of
meeting all masks at times $0,\ldots,n$ is at most $\sqrt{μ_0μ_n}$ times the product over
steps $i\lt n$ of $λ_i+(1-λ_i)\sqrt{μ_iμ_{i+1}}$, where $μ_i=|B_i|/N$. The zero-step case
includes just the first mask. Neither symmetry nor commutation of the kernels is required.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17 p. 93 and Claim 4.21 p. 97 treat one fixed mask and kernel. The rectangular factors, moving sequence and endpoint prefactor in this explicit path-law bound are derived here.
