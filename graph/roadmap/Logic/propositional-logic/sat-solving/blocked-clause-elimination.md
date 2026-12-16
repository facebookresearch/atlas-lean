# Blocked clause elimination

Let $F$ be a CNF formula, a set of clauses, and call a clause of $F$ blocked if some literal [blocks it](blocked-clauses.md)
with respect to $F$.

1. Removing a blocked clause from $F$ preserves satisfiability.
2. If $C \in F$ is blocked with respect to $F$, then every other clause of $F$ blocked with respect to $F$ is blocked with
   respect to $F \setminus \{C\}$.
3. Consequently *blocked clause elimination* is confluent: if each of two sets of clauses arises from $F$ by finitely many
   removals of a clause blocked with respect to the current set, and no clause of either set is blocked with respect to
   that set, then the two sets are equal.

## Sources

- M. Järvisalo, A. Biere and M. Heule, "Blocked clause elimination", in *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2010)*, LNCS 6015, Springer, 2010, pp. 129–144, <https://fmv.jku.at/papers/JarvisaloBiereHeule-TACAS10.pdf>, Section 4: Definitions 1 and 2 (blocking literals and blocked clauses), Proposition 2 (removal preserves satisfiability, due to Kullmann), Proposition 3 and Proposition 4 (confluence).
