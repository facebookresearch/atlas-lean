# Undecidability of emptiness for deterministic checking stack automata with two counters

No algorithm decides, given a one-way deterministic checking stack automaton $D$ with two reversal-bounded counters, whether $L(D)=\varnothing$. The input to the decision problem is the machine description, including the reversal bound, not a machine together with a word. The empty word counts as a word that $D$ might accept.

Ibarra and McQuillan transfer undecidability of nondeterministic membership to deterministic emptiness. Given a nondeterministic machine $M$ and a word $w$, first encode $w$ in the finite control to test its acceptance on empty input. As in Proposition 2, disallow acceptance on nonempty input: the resulting machine has a nonempty language exactly when $M$ accepts $w$. The transition-label construction then gives a deterministic machine with the same emptiness answer. An emptiness decision procedure would therefore decide membership for $M$.

## Depends on

- [One-way deterministic checking stack automata with reversal-bounded counters](dcsacm.md)
- [The emptiness problem](emptiness-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of membership with a nondeterministic checking stack and two counters](membership-for-nondeterministic-checking-stack.md)
- [Testing a fixed word on empty input](fixed-word-empty-input.md)
- [Transition labels preserve emptiness under determinization](transition-label-simulation.md)

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Corollary 10, from Propositions 2 and 9; Lemma 1 and the proof of Proposition 2 give the constructions.
