# The ouroboros problem is semi-decidable on groups with solvable word problem

On a finitely generated group whose word problem is decidable, the existence of an ouroboros for a given tileset graph is semi-decidable.

Let $G$ be a group with a finite generating set $S$, and suppose that the [word problem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md) of $G$ is solvable with respect to $S$. Then the [ouroboros problem](domino-snake-problems-on-groups.md) for $(G,S)$ is in $\Sigma^0_1$: some procedure, given a tileset graph $\Gamma$ for $(G,S)$, halts and accepts exactly when a $\Gamma$-ouroboros exists, and runs forever otherwise; that is, the problem is [recognizable](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Solvable word problem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59; read in arXiv:2307.12655v1, <https://arxiv.org/pdf/2307.12655v1>, whose numbering is used: Section 3.1, Proposition 2 and its proof, pp. 5–6.
