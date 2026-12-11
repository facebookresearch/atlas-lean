# Transition labels preserve emptiness under determinization

Let $k\geq 1$. Given a one-way nondeterministic checking stack automaton $M$ with $k$ reversal-bounded counters, one can effectively construct a one-way deterministic checking stack automaton $D$ with the same store types such that $L(D)=\varnothing$ if and only if $L(M)=\varnothing$. Here $L$ denotes the accepted language. The alphabets need not be the same.

Ibarra and McQuillan give each transition of $M$ a distinct label. An input to $D$ specifies the successive transitions to simulate. The simulator reads one label per transition and performs the same store instructions. When the simulated input head stays in place, the next transition, if any, must still read the same input symbol of $M$. The construction preserves the existence of an accepting computation, not the word accepted by that computation.

## Depends on

- [One-way nondeterministic checking stack automata with reversal-bounded counters](ncsacm.md)
- [One-way deterministic checking stack automata with reversal-bounded counters](dcsacm.md)
- [The emptiness problem](emptiness-problem.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Proposition 2, proof of the equivalence of items 1 and 2, for the complete classes of Section 2.
