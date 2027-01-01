# Decidability of the guidable parity index problem

**Theorem.** Under the complete max-parity convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md) and [guidable parity tree automata](guidable-parity-tree-automata.md), given a regular language $L \subseteq \mathrm{Tr}_\Sigma$ of infinite binary trees (presented by a complete nondeterministic parity tree automaton) and a priority index $C = \{i, \dots, j\} \subseteq \mathbb{N}$, it is decidable whether there exists a complete guidable $C$-parity tree automaton recognizing $L$. Moreover, such a guidable $C$-parity tree automaton can be effectively constructed whenever one exists, and the decision algorithm runs in 2-EXPTIME.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Guidable parity tree automata](guidable-parity-tree-automata.md)

## Proof depends on

- [Every regular tree language is recognized by a guidable parity tree automaton](existence-of-guidable-parity-tree-automata.md)
- [Büchi–Landweber theorem](../../muller-rabin-and-streett-games/buchi-landweber-theorem.md)

## Remarks

The source's claims beyond the statement above. Under the complete (trimmed) nondeterministic presentation of [game tree automata](game-tree-automata.md) (with a non-initial all-accepting state $\top$ of even priority), every complete deterministic automaton is a game automaton up to adjoining such a disjoint non-initial state $\top$, and Niwiński and Skrzypczak prove that every game automaton is guidable, yielding the strict stratification $\text{Deterministic} \subsetneq \text{Game} \subsetneq \text{Guidable}$ in which each successive class recognizes strictly more languages and guidable automata recognize all regular tree languages (MFCS 2021, Section 2, p. 81:3, and Section 4, Proposition 9 and equation (1), p. 81:7). They also establish index transfer across these classes for complete automata: if $L \subseteq \mathrm{Tr}_\Sigma$ is recognized by some complete deterministic automaton and by some complete guidable $C$-parity automaton, then $L$ is recognized by a complete deterministic $C$-parity automaton; likewise, if $C$ contains an even priority and $L$ is recognized by some game automaton and by some complete guidable $C$-parity automaton, then $L$ is recognized by a game $C$-parity automaton (Section 6, Proposition 19, p. 81:12, whose game-automaton proof adjoins a state $\top$ of even priority). Consequently, the guidable index does not match the general nondeterministic index: for every priority index $C = \{i, \dots, j\} \subseteq \mathbb{N}$, there exists a regular tree language $L$ recognized by some complete deterministic automaton and by some nondeterministic $\{1, 2\}$-parity (Büchi) automaton, but not by any complete deterministic, game, or guidable $C$-parity automaton (Section 6, Corollary 24, p. 81:13).

## Sources

- D. Niwiński and M. Skrzypczak, "On Guidable Index of Tree Automata", *46th International Symposium on Mathematical Foundations of Computer Science (MFCS 2021)*, LIPIcs 202, Schloss Dagstuhl, 2021, pp. 81:1–81:14, doi:10.4230/LIPIcs.MFCS.2021.81: Section 5, Theorem 12, Proposition 13, and Corollary 14, pp. 81:9–81:10 (decidability, effective construction, and 2-EXPTIME bound), Section 4, Proposition 9 and equation (1), p. 81:7, and Section 6, Proposition 19 and Corollary 24, pp. 81:12–81:13.
