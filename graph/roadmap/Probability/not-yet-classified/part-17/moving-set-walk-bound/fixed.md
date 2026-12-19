# Static specialization retaining the first mask

On a finite nonempty state space with
decidable equality, one fixed doubly stochastic kernel with centered contraction $0\le λ\le1$
and one set of density $μ$ give a uniform-start survival bound $μ[λ+(1-λ)μ]^n$ over $n$ steps
($n+1$ samples). This explicitly retains the exact probability $μ$ of starting inside the set.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17 p. 93 states $[μ+λ(1-μ)]^{n+1}$ in this indexing. Here the initial factor is $μ$, which improves that factor if $μ<1$ and $λ>0$.
