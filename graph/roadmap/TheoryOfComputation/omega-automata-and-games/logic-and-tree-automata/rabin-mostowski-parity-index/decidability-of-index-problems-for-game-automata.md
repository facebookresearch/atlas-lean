# Decidability of the Rabin–Mostowski index problems for game automata

**Theorem.** Under the min-parity convention for [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md) and [alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md), for languages of infinite binary trees recognized by total [game tree automata](game-tree-automata.md), all three Rabin–Mostowski index problems are decidable:

1. the nondeterministic index problem (given a total game automaton $\mathcal{A}$, an initial state $q_I$, and a priority index $(i, j)$, decide whether $L(\mathcal{A}, q_I)$ is recognized by a nondeterministic parity tree automaton of index $(i, j)$);
2. the alternating index problem (decide whether $L(\mathcal{A}, q_I)$ is recognized by an alternating parity tree automaton of index $(i, j)$);
3. the weak alternating index problem (decide whether $L(\mathcal{A}, q_I)$ is recognized by a weak alternating parity tree automaton of weak index $(i, j)$).

## Depends on

- [Game tree automata](game-tree-automata.md)
- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)

## Proof depends on

- [Decidability of the nondeterministic parity index for deterministic tree automata](decidability-of-nondeterministic-index-for-deterministic-automata.md)
- [Deciding safety and reachability feasibility is EXPTIME-complete](decidability-of-safety-and-reachability-feasibility.md)
- [Reversing priorities exchanges the min-parity and max-parity conditions](../../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md)
- [Strictness of the alternating Mostowski index hierarchy on infinite binary trees](strictness-of-alternating-mostowski-hierarchy.md)
- [Rabin's basis theorem](../../automata-on-infinite-trees/rabin-s-basis-theorem.md)
- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Parity games on arbitrary arenas are positionally determined](../../muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Remarks

The source's claims beyond the statement above. Given an arbitrary alternating parity tree automaton $\mathcal{A}$ and an initial state $q_I$, it is also decidable whether $L(\mathcal{A}, q_I)$ is recognized by some game automaton, and when it is, an equivalent game automaton can be effectively constructed from $\mathcal{A}$ and $q_I$ (Facchini, Murlak, and Skrzypczak, authors' copy arXiv:1506.02153v2, Section 7, Theorem 7.12, p. 0:37). For game automata, the nondeterministic index problem reduces to the deterministic-input case via an effective deterministic strategy-tree automaton $\mathcal{D}$ (Section 4, Proposition 4.1, p. 0:9). Substitution preserves the nondeterministic, alternating, and weak alternating indices in the class of game automata (Proposition 4.2, p. 0:10; Proposition 5.18, p. 0:21; Proposition 6.9, p. 0:29); conversely, over a fixed alphabet $A$ with at least two letters, for any substitution-closed class $\mathfrak{C}$ of alternating automata without trivial transitions whose members include automata for $\emptyset$, $\mathrm{Tr}_A$, and some language of nontrivial index, substitution can preserve the index in $\mathfrak{C}$ only if no automaton in $\mathfrak{C}$ contains an ambiguous transition (Section 3, Fact 2, pp. 0:6–0:7). The class of game-automaton languages is closed under complementation, is closed under neither union nor intersection, and contains the game languages $W_{i, j}$ at every level of the alternating index hierarchy (Section 3, p. 0:7).

## Sources

- A. Facchini, F. Murlak, and M. Skrzypczak, "Index Problems for Game Automata", *ACM Transactions on Computational Logic* 17(4), Article 24 (2016), pp. 24:1–24:38, doi:10.1145/2946800 (not read; unverified); read as the authors' copy arXiv:1506.02153v2, dated 31 May 2016 (<https://arxiv.org/abs/1506.02153v2>), whose page numbers are used: Section 1, Theorem 1.2, p. 0:3, Section 3, Fact 2 and pp. 0:6–0:7, Section 4, Propositions 4.1 and 4.2, pp. 0:9–0:10, Section 5, Proposition 5.18, p. 0:21, Section 6, Proposition 6.9, p. 0:29, and Section 7, Theorem 7.12, p. 0:37 (collecting results from A. Facchini, F. Murlak, and M. Skrzypczak, *Rabin-Mostowski Index Problem: A Step beyond Deterministic Automata*, LICS 2013, pp. 499–508 (not read; unverified), and *On the weak index problem for game automata*, WoLLIC 2015, pp. 93–108 (not read; unverified)).
