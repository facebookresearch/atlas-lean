# Flat regular languages for negated containment

A regular language is flat when it is a finite union of concatenations of fixed words and iterated fixed words.

Fix a finite alphabet $\Sigma$. A language $L\subseteq\Sigma^*$ is *flat* if there are finitely many indices $i$ and, for each $i$, fixed words $w_{i,0},v_{i,1},w_{i,1},\ldots,v_{i,k_i},w_{i,k_i}\in\Sigma^*$ such that

$$
L=\bigcup_i w_{i,0}v_{i,1}^*w_{i,1}\cdots v_{i,k_i}^*w_{i,k_i}.
$$

A regular language that has no such expression is *non-flat*. This is the language-flatness notion used in the negated-containment decision procedure.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2, “Languages”, equation (1).
