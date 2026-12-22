# Cylindrical Algebraic Decomposition (CAD) and sign-invariance

A Cylindrical Algebraic Decomposition of $\mathbb{R}^k$ is a sequence of finite partitions $\mathcal{S}_1, \dots, \mathcal{S}_k$ of $\mathbb{R}^1, \dots, \mathbb{R}^k$ into semialgebraic cells arranged in cylinders of graphs and bands, adapted to a finite polynomial family $P$ when each $p \in P$ has constant sign on every cell.

Fix an integer $k \ge 1$ and ordered real variables $(x_1, \dots, x_k)$.

**Definition (Collins; Basu, Definitions 2.2–2.3).** A *Cylindrical Algebraic Decomposition* (CAD) of $\mathbb{R}^k$ is a sequence $\mathcal{S}_1, \dots, \mathcal{S}_k$, where each $\mathcal{S}_i$ is a finite partition of $\mathbb{R}^i$ into semialgebraic subsets called *cells of level $i$*, satisfying:

- Every cell $S \in \mathcal{S}_1$ is either a single point or an open interval in $\mathbb{R}$.
- For every $1 \le i < k$ and every cell $S \in \mathcal{S}_i$, there exist finitely many continuous semialgebraic functions $\xi_{S,1} < \dots < \xi_{S,\ell_S} : S \to \mathbb{R}$ ($\ell_S \ge 0$) such that the cylinder $S \times \mathbb{R} \subset \mathbb{R}^{i+1}$ is the disjoint union of cells of $\mathcal{S}_{i+1}$ consisting of:
  - *sections:* the graphs $\{(x', x_{i+1}) \in S \times \mathbb{R} : x_{i+1} = \xi_{S,j}(x')\}$ ($1 \le j \le \ell_S$); and
  - *sectors (bands):* $\{(x', x_{i+1}) \in S \times \mathbb{R} : \xi_{S,j}(x') < x_{i+1} < \xi_{S,j+1}(x')\}$ ($0 \le j \le \ell_S$, with $\xi_{S,0} = -\infty$ and $\xi_{S,\ell_S+1} = +\infty$).

Given a finite family $P \subset \mathbb{R}[x_1, \dots, x_k]$, a subset $S \subseteq \mathbb{R}^k$ is *$P$-sign-invariant* if every $p \in P$ has constant sign ($> 0$, $< 0$, or $= 0$) on $S$, and a CAD of $\mathbb{R}^k$ is *adapted to $P$* if every cell $C \in \mathcal{S}_k$ is $P$-sign-invariant.

## Depends on

- [Semialgebraic set](../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)

## Proof depends on

- [Semialgebraic set](../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)

## Sources

- S. Basu, "Algorithms in real algebraic geometry: a survey", in *Real Algebraic Geometry*, Panoramas et Synthèses 51, SMF, 2017, author's copy [https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf) (Section 2.1.2, Definitions 2.2 and 2.3: cylindrical algebraic decomposition and $P$-invariance).
- E. Ábrahám, J. H. Davenport, M. England, and G. Kremer, "Deciding the consistency of non-linear real arithmetic constraints with a conflict driven search using cylindrical algebraic coverings", *Journal of Logical and Algebraic Methods in Programming* 119:100633, 2021, [doi:10.1016/j.jlamp.2020.100633](https://doi.org/10.1016/j.jlamp.2020.100633), author's copy [https://gereon-kremer.de/static/2021-jlamp-coverings.pdf](https://gereon-kremer.de/static/2021-jlamp-coverings.pdf) (Section 2.2: CAD cells, sections, and sectors).
- G. E. Collins, "Quantifier elimination for real closed fields by cylindrical algebraic decomposition", in *Automata Theory and Formal Languages*, LNCS 33, Springer, 1975, pp. 134–183, [doi:10.1007/3-540-07407-4_17](https://doi.org/10.1007/3-540-07407-4_17) (Section 2: original definition of CAD).
