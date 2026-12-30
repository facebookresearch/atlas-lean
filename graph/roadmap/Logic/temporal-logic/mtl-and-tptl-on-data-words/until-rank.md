# Until-rank in MTL and TPTL

The *until-rank* $r(\varphi)$ of an MTL or TPTL formula $\varphi$ is the maximum number of until operators on a path from the root of its syntax tree to a leaf, after expanding abbreviations.

- A proposition or a register test has rank $0$.
- Negation and register binding preserve the rank of their operand.
- Conjunction takes the maximum of the two ranks.
- Both $\alpha\,\mathsf U_I\,\beta$ in MTL and $\alpha\,\mathsf U\,\beta$ in TPTL have rank $1+\max\{r(\alpha),r(\beta)\}$.

For $k\in\mathbb N$, $\mathrm{MTL}_k$ and $\mathrm{TPTL}_k$ consist of the formulas of the respective logics of rank at most $k$.

## Depends on

- [MTL formulas with integer intervals](mtl-formulas.md)
- [TPTL formulas with registers](tptl-formulas.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
