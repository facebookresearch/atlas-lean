# Every nonempty stable property of limit set dynamics is undecidable

No algorithm decides a property of limit set dynamics that holds of at least one cellular automaton and only of stable ones.

**Theorem.** Let $\mathcal{P}$ be a [property of limit set dynamics](properties-of-limit-set-dynamics.md) that is nonempty and is a *stable property*: every one-dimensional cellular automaton $(A^{\mathbb{Z}}, F)$ with $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$ is [stable](limit-sets-and-attractors-of-cellular-automata.md). Then $\mathcal{P}$ is undecidable.

## Proof sketch

The proof reduces nilpotency for cellular automata with a spreading state. Taking $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$ and an automaton $(B^{\mathbb{Z}}, G)$ with a spreading state that is stable exactly when it is nilpotent, the recoded product of $(A^{\mathbb{Z}}, F)$ with $(B^{\mathbb{Z}}, G)$ has rule number in $\mathcal{P}$ exactly when $(B^{\mathbb{Z}}, G)$ is nilpotent.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)
- [Properties of limit set dynamics](properties-of-limit-set-dynamics.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nilpotency of cellular automata with a spreading state is undecidable](nilpotency-with-a-spreading-state-is-undecidable.md)
- [A cellular automaton with a spreading state has a nilpotent or unstable companion](nilpotent-or-unstable-spreading-state-companion.md)

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Theorem 3.4 with its proof, and Definitions 2.4 and 3.1.
