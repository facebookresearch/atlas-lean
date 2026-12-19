# Computing a Sylow basis in deterministic polynomial time

**Lemma (Rosenbaum, Lemma 9.4).** Given the multiplication table of a finite solvable group $G$, one can find a Sylow basis of $G$ deterministically in time polynomial in $|G|$.

## Depends on

- [Sylow bases of finite groups](basis.md)

## Proof depends on

- [Computing a Sylow system in deterministic polynomial time](computing-a-sylow-system.md)
- [From a system of complements to a Sylow basis](intersection-correspondence.md)

## Proof

First compute a Sylow system of complements. For each prime $p$ dividing $|G|$, keep the elements that lie in every member of the system other than the complement indexed by $p$. This evaluates the intersection formula in polynomial time. The resulting subgroups form a Sylow basis by the correspondence.

## Sources

- D. J. Rosenbaum, [*Breaking the $n^{\log n}$ Barrier for Solvable-Group Isomorphism*](https://arxiv.org/pdf/1205.0642v6), arXiv:1205.0642v6 (11 December 2013), Appendix B.1, Corollary B.7, Proposition B.8, and Lemma 9.4, p. 31; abstract for the multiplication-table input convention.
