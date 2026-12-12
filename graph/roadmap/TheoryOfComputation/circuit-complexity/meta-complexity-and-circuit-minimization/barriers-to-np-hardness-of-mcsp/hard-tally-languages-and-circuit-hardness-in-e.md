# Under Hypothesis H, truth-table completeness forces exponential circuits in E

Assume there is a tally language in $\mathrm{NP}$ outside deterministic time $2^{n^{\varepsilon}}$ for some $\varepsilon>0$ (Hypothesis H). If MCSP is complete for $\mathrm{NP}$ under polynomial-time truth-table reductions, then there exist a constant $\rho>0$ and a language $L\in\mathrm E$ such that, for infinitely many $m$, every Boolean circuit deciding $L$ on all $m$-bit inputs has size greater than $2^{\rho m}$.

## Proof sketch

Apply completeness to the hard tally language. A well-formed large negative MCSP query gives a truth table whose circuit complexity exceeds its threshold; a logarithmic advice string selects such a query at infinitely many tally lengths. Hitchcock and Pavan then invoke their Observation 2.8 to obtain the language in $\mathrm E$.

## Depends on

- [The hard tally language hypothesis](hard-tally-language-hypothesis.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [Selecting a hard truth table with logarithmic advice](hard-truth-tables-with-logarithmic-advice.md)
- [From hard outputs with advice to one language in E](hard-output-to-uniform-language.md)

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, circuit-size convention, Section 2, p. 239; Theorem 4.3 and its proof, pp. 243–244.
