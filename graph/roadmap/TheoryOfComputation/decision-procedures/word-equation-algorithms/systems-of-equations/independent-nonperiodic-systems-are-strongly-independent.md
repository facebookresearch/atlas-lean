# Independent nonperiodic systems on three unknowns are strongly independent

An independent system on three unknowns with at least two equations and a nonperiodic solution is strongly independent.

Let $T$ be an independent system of constant-free word equations over $\{x_1,x_2,x_3\}$, let $|T|\ge2$, and suppose $T$ has a nonperiodic solution. Then, for every $E\in T$, there is a rank-$2$ solution of $T\setminus\{E\}$ that does not solve $E$.

Indeed, every pair of equations from $T$ is independent and has the common nonperiodic solution, so every equation is balanced. An independence witness for deleting $E$ cannot be periodic, because a periodic morphism solves every balanced equation. Its principal divisor still solves $T\setminus\{E\}$ and still fails $E$, and the defect effect gives that divisor rank $2$.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Independent pairs on three unknowns with a nonperiodic solution are balanced](independent-pairs-on-three-unknowns-are-balanced.md)
- [Periodic morphisms solve balanced equations](periodic-morphisms-solve-balanced-equations.md)
- [Principal-solution factorization and the defect effect](principal-solution-factorization-and-defect.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 4, the balance discussion and Corollary 24
- Tero Harju, Dirk Nowotka, "On the independence of equations in three variables", *Theoretical Computer Science* 307(1) (2003), 139–172, the balance theorem used for each pair
