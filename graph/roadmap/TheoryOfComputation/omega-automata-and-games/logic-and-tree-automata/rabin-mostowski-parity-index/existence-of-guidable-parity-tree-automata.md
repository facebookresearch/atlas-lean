# Every regular tree language is recognized by a guidable parity tree automaton

**Theorem.** For every regular language $L \subseteq \mathrm{Tr}_\Sigma$ of infinite binary trees over a finite nonempty alphabet $\Sigma$, there exists a [guidable nondeterministic parity tree automaton](guidable-parity-tree-automata.md) recognizing $L$. Moreover, such a guidable automaton can be effectively constructed from any given nondeterministic parity tree automaton recognizing $L$.

## Depends on

- [Guidable parity tree automata](guidable-parity-tree-automata.md)

## Proof depends on

- [Complementation of parity tree automata](../../automata-on-infinite-trees/complementation-of-parity-tree-automata.md)
- [Uniform positional winning strategies on winning regions](../../parity-games/uniform-positional-winning-strategies-on.md)
- [Rabin games are positionally determined for the Rabin player](../../muller-rabin-and-streett-games/rabin-games-are-positionally-determined.md)

## Remarks

The source's claims beyond the statement above. Under the completeness convention of [guidable parity tree automata](guidable-parity-tree-automata.md), requiring $\mathcal{A}$ to be guided by every complete nondeterministic parity tree automaton $\mathcal{B}$ with $L(\mathcal{B}) = L(\mathcal{A})$ is equivalent to requiring it for every complete $\mathcal{B}$ with $L(\mathcal{B}) \subseteq L(\mathcal{A})$ (Löding, Section 4.3, Remark 4.5, p. 73). Every complete deterministic parity tree automaton is guidable, whereas unambiguity and guidability are incomparable (Löding, Remark 4.6, p. 75; Niwiński and Skrzypczak, MFCS 2021, Section 2, p. 81:3, and Section 4, p. 81:6). The construction of a guidable automaton incurs an unavoidable doubly exponential blow-up in the number of states: for each $n \ge 1$ there is a language $T_n \subseteq \mathrm{Tr}_{\{a, b\}}$ accepted by a parity tree automaton with $2n + 2$ states such that every guidable parity tree automaton for $T_n$ has at least $2^{2^n} - 2$ states (Löding, Proposition 4.8, p. 77). Given two complete parity tree automata $\mathcal{A}$ and $\mathcal{B}$, it is decidable whether $\mathcal{B}$ guides $\mathcal{A}$, and given $\mathcal{A}$ it is decidable whether $\mathcal{A}$ is guidable (Löding, Propositions 4.9–4.11, p. 79; Niwiński and Skrzypczak, MFCS 2021, Proposition 4, Lemma 5, and Corollary 8, pp. 81:5–81:6, which also explicitly proves transitivity of $\hookrightarrow$ and handles the empty-language corner case via productive transitions).

## Sources

- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 4.3, Theorem 4.7, pp. 75–76 (effective existence of guidable parity tree automata), Remark 4.5, p. 73, Remark 4.6, p. 75, Proposition 4.8, p. 77, and Propositions 4.9–4.11, p. 79.
- D. Niwiński and M. Skrzypczak, "On Guidable Index of Tree Automata", *46th International Symposium on Mathematical Foundations of Computer Science (MFCS 2021)*, LIPIcs 202, Schloss Dagstuhl, 2021, pp. 81:1–81:14, doi:10.4230/LIPIcs.MFCS.2021.81: Section 2, Theorem 1 and Lemma 3, pp. 81:4–81:5 (effective construction of guidable automata, citing T. Colcombet and C. Löding, *The non-deterministic Mostowski hierarchy and distance-parity automata*, ICALP 2008, LNCS 5126, pp. 398–409, doi:10.1007/978-3-540-70583-3_33, Theorem 1 (not read; unverified)) and Section 3, Proposition 4, Lemma 5, and Corollary 8, pp. 81:5–81:6.
- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 2.4, Theorem 6, p. 160:8.
