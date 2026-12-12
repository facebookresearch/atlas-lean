# The Pin–Frankl bound for compressing a subset

Let $P$ be a $k$-element subset of the states of a complete deterministic finite automaton on $n$ states, where $2\le k\le n$. A word $v$ *compresses* $P$ if its image $P\cdot v$ has fewer than $k$ states. If any word compresses $P$, a shortest such word has length at most $\binom{n-k+2}{2}$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [A shortest compressing word gives a 2-renewing sequence](shortest-compressing-words-renew-pairs.md)
- [Frankl’s bound for 2-renewing sequences](frankl-bound-for-two-renewing-sequences.md)

## Sources

- M. V. Volkov, [“Synchronization of finite automata”](https://doi.org/10.4213/rm10005e), *Russian Mathematical Surveys* 77 (2022), 819–891, §3.2, Corollary 3.1.
