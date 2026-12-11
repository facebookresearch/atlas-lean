# Truth-table completeness of MCSP separates EXP from ZPP

Suppose MCSP is complete for $\mathrm{NP}$ under polynomial-time truth-table reductions: it is in $\mathrm{NP}$ and every language in $\mathrm{NP}$ has such a reduction to it. Then $\mathrm{EXP}\ne\mathrm{ZPP}$, and for some constant $\varepsilon>0$,

$$
\mathrm{EXP}\ne\mathrm{NP}\cap\mathrm{SIZE}\!\left(2^{n^{\varepsilon}}\right).
$$

Here $\mathrm{SIZE}(s(n))$ is the class of languages with nonuniform Boolean circuits of size bounded by $s(n)$ at input length $n$.

## Proof sketch

Hitchcock and Pavan split on their hard tally language hypothesis. If it fails, a tally language in $\mathrm{EXP}$ outside deterministic time $2^n$ is not in $\mathrm{NP}$. This case separates $\mathrm{EXP}$ from $\mathrm{ZPP}$, which is contained in $\mathrm{NP}$, and from the stated subclass of $\mathrm{NP}$.

If the hypothesis holds, Theorem 4.3 supplies a language in $\mathrm E$ of exponential circuit complexity at infinitely many lengths. This gives the circuit-size separation for $\mathrm{EXP}$. The authors use infinitely-often derandomization of $\mathrm{ZPP}$ and the time hierarchy for the other separation.

The [Murray–Williams theorem](../../minimum-circuit-size-problem/murray-williams-consequences-of-mcsp-np-hardness.md) treats polynomial-time many-one reductions.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [The hard tally language hypothesis](hard-tally-language-hypothesis.md)
- [The tally time hierarchy used in the EXP separation](tally-time-hierarchy-in-exp.md)
- [Under Hypothesis H, truth-table completeness forces exponential circuits in E](hard-tally-languages-and-circuit-hardness-in-e.md)
- [The infinitely-often derandomization of ZPP](infinitely-often-zpp-derandomization.md)
- [The time hierarchy against infinitely-often polynomial time](infinitely-often-time-hierarchy-for-exp.md)
- [ZPP is contained in RP](../../../complexity-classes/time-and-space-complexity-classes/zpp-subset-rp.md)
- [RP is contained in NP](../../../randomized-and-quantum-complexity/bounded-error-probabilistic-classes-rp-and-bpp/rp-subset-np.md)

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Corollary 4.4, p. 244, using the two cases in the proof of Corollary 4.2, p. 243.
- C. D. Murray and R. R. Williams, [“On the (Non) NP-Hardness of Computing Circuit Complexity”](https://doi.org/10.4086/toc.2017.v013a004), *Theory of Computing* 13 (2017), Theorem 1.6 (many-one case).
