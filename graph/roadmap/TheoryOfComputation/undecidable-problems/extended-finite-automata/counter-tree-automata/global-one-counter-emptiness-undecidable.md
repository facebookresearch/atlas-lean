# Undecidability of global one-counter tree automaton emptiness

There is no algorithm that, given a finite description of a global one-counter tree automaton $\mathcal A$, always halts and decides whether $L(\mathcal A)=\varnothing$. The question is whether **any** finite ground tree can be produced from the initial state with counter zero; acceptance places no restriction on the value of the single global counter at the end.

## Proof sketch

Emptiness for R-mode indexed counter grammars is undecidable. From the finite production list of such a grammar $G$, Herrmann and Mörbitz construct the states and transitions of a tree automaton $\mathcal A_G$. The automaton accepts at least one tree exactly when $G$ has a successful derivation of at least one word. Thus a proposed emptiness algorithm could be run on the computed description of $\mathcal A_G$ to decide whether $L_R(G)$ is empty.

## Depends on

- [Global one-counter tree automata and their languages](global-one-counter-tree-automaton.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of R-mode indexed counter grammars is undecidable](r-mode-counter-grammar-emptiness-undecidable.md)
- [Computation trees preserve nonemptiness](counter-grammar-computation-trees.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- L. Herrmann and R. Mörbitz, [“Global one-counter tree automata”](https://doi.org/10.1016/j.tcs.2026.115840), *Theoretical Computer Science* 1071 (2026), 115840. [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1), §5.1, Theorem 1, and Appendix C.1, Lemma 8.
- J. Duske, M. Middendorf and R. Parchmann, [“Indexed counter languages”](https://doi.org/10.1051/ita/1992260100931), *RAIRO – Theoretical Informatics and Applications* 26 (1992), §5, Theorem 5.1.
