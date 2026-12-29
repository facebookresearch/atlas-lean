# Single-sided games of repeating values with future obligations are undecidable

Over an infinite data domain, no algorithm decides, for single-sided games of repeating values with winning conditions built from non-nested future equality obligations, whether the system has a winning strategy, even if only one Boolean variable of the environment and three data variables of the system occur.

**Theorem.** Fix an infinite data domain $D$. Under a standard effective encoding of formulas, there is no algorithm that decides, for a single-sided formula $\varphi$ of $\mathrm{LRV}[\top, \approx, \rightarrow]$, whether the system has a winning strategy over $D$ when $\varphi$ serves as the winning condition of the [game](logic-of-repeating-values-and-its-games.md). This remains so when the input formulas are restricted to those whose variables are one Boolean variable of the environment and three data variables of the system.

## Depends on

- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): the undecidable problem the reduction starts from.
- [Single-sided future games with three data variables simulate two-register Minsky programs](single-sided-future-games-with-three-data-variables-simulate-minsky-programs.md): the reduction.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Single-sided games whose winning conditions use only past obligations, $\mathrm{LRV}[\top, \leftarrow]$, are decidable; see [single-sided LRV games with past obligations are decidable](single-sided-lrv-past-decidable.md) (Section 5, p. 1:14, with Proposition 5.1, p. 1:14, and Lemma 5.3, p. 1:18). So are single-sided games for the fragment $\mathrm{LRV}[\langle \mathsf{X}^{-1}, \mathsf{S}\rangle, \approx, \leftarrow]$, whose past obligations are equalities only and whose guards use only past operators; it does not cover disequality obligations (Section 7, p. 1:29, and Theorem 7.2, p. 1:35). As of the source (2020), the case of fewer than three data variables of the system was open (the remark after Theorem 6.1, p. 1:24, and Section 9, p. 1:41).

## Sources

- D. Figueira, A. Majumdar and M. Praveen, *Playing with Repetitions in Data Words Using Energy Games*, Logical Methods in Computer Science 16(3), 2020, paper 1, [doi:10.23638/LMCS-16(3:1)2020](https://doi.org/10.23638/LMCS-16(3:1)2020); read as [arXiv:1802.07435v7](https://arxiv.org/abs/1802.07435v7): Theorem 6.1 and the remark after it, p. 1:24, with its proof in Section 6, pp. 1:24–1:29; for the remarks, Section 5 (p. 1:14) with Proposition 5.1 (p. 1:14) and Lemma 5.3 (p. 1:18), Section 7 (p. 1:29) with Theorem 7.2 (p. 1:35), and Section 9 (p. 1:41).
