# Every nonempty unique subshift attractor property of limit set dynamics is undecidable

No algorithm decides a property of limit set dynamics that holds of at least one cellular automaton and only of automata whose limit set is their one subshift attractor.

**Theorem.** Let $\mathcal{P}$ be a [property of limit set dynamics](properties-of-limit-set-dynamics.md) that is nonempty and is a *unique subshift attractor property*: for every one-dimensional cellular automaton $(A^{\mathbb{Z}}, F)$ with $\#(A^{\mathbb{Z}}, F) \in \mathcal{P}$, the limit set $\Omega_F$ is the only [subshift attractor](limit-sets-and-attractors-of-cellular-automata.md) of $(A^{\mathbb{Z}}, F)$. Then $\mathcal{P}$ is undecidable.

The proof reduces nilpotency for cellular automata with a spreading state through the recoded product of the proof for stable properties. When the automaton with the spreading state is not nilpotent, that product has two distinct subshift attractors, so its rule number lies outside $\mathcal{P}$.

## Depends on

- [Limit sets, attractors and stability of cellular automata](limit-sets-and-attractors-of-cellular-automata.md)
- [Properties of limit set dynamics](properties-of-limit-set-dynamics.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nilpotency of cellular automata with a spreading state is undecidable](nilpotency-with-a-spreading-state-is-undecidable.md)
- [Every nonempty stable property of limit set dynamics is undecidable](stable-properties-of-limit-set-dynamics.md)

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Theorem 3.5 with its proof, which reuses the construction in the proof of Theorem 3.4, and Definitions 1.5, 2.4 and 3.2.
