# Computing a Sylow system in deterministic polynomial time

**Corollary (Rosenbaum, Corollary B.7).** Given the multiplication table of a finite solvable group $G$, one can find a Sylow system of complements deterministically in time polynomial in $|G|$.

## Depends on

- [Sylow systems of complements](system.md)

## Proof depends on

- [Computing a Hall π-subgroup in deterministic polynomial time](computing-a-hall-pi-subgroup.md)

## Proof

For each prime $p$ dividing $|G|$, apply the Hall subgroup algorithm with $\pi$ equal to the set of all prime divisors of $|G|$ other than $p$. The resulting Hall subgroups, indexed by the omitted primes, form a Sylow system of complements.

## Sources

- D. J. Rosenbaum, [*Breaking the $n^{\log n}$ Barrier for Solvable-Group Isomorphism*](https://arxiv.org/pdf/1205.0642v6), arXiv:1205.0642v6 (11 December 2013), Appendix B.1, Definition B.3 and Lemma B.6, p. 30, and Corollary B.7, p. 31; abstract for the multiplication-table input convention.
