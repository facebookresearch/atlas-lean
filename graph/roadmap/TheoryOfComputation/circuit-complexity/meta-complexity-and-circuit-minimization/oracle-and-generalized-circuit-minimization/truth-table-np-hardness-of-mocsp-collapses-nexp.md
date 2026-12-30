# Truth-table NP-hardness of MOCSP and small circuits for EXP collapse NEXP to EXP

A *polynomial-time truth-table reduction* from a language $A$ to a language $B$ computes from each string $x$, in polynomial time, a list of queries $q_1, \ldots, q_k$ fixed before any answer is known, and then decides whether $x \in A$ in polynomial time from $x$ and the bits telling whether each $q_j$ lies in $B$.

**Proposition (Ilango, after Murray and Williams).** Suppose every language in NP reduces to [MOCSP](mocsp-circuit-minimization-with-an-input-oracle.md) by a polynomial-time truth-table reduction. If $\mathrm{EXP} \subseteq \mathrm{P/poly}$, then $\mathrm{NEXP} = \mathrm{EXP}$.

## Depends on

- [MOCSP: circuit minimization with an oracle truth table in the input](mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [The circuit complexity of a substring of a truth table](../../minimum-circuit-size-problem/circuit-complexity-of-a-substring.md)
- [Logspace-uniform Boolean circuits characterize textbook polynomial time](../../../complexity-classes/time-and-space-complexity-classes/logspace-uniform-circuit-characterization/logspace-uniform-circuits-characterize-p.md)

## Expansion

A good expansion adds pages for routine steps of the source's proof that no page states: padding a language in nondeterministic time $2^{n^c}$ into NP; a bound of $\mathrm{CC}^O(T)$, which counts wires, that is linear in the gate count $\mathrm{CC}(T)$ for truth tables of at least two bits, and the oracle circuit size of one-bit truth tables; the count of oracle circuits of bounded size and the polynomial-time evaluation of an oracle circuit on a truth table, with which the proof answers each query by brute force (p. 34:26); and the inclusion $\mathrm{EXP} \subseteq \mathrm{NEXP}$.

## Sources

- Rahul Ilango, *Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]*, 11th Innovations in Theoretical Computer Science Conference (ITCS 2020), Leibniz International Proceedings in Informatics (LIPIcs) 151, pp. 34:1–34:26, 2020, <https://doi.org/10.4230/LIPIcs.ITCS.2020.34> (CC BY 3.0): Appendix B, Proposition B.1 and its proof, pp. 34:25–34:26, which cites the substring fact from Murray and Williams.
- Cody D. Murray and R. Ryan Williams, *On the (Non) NP-Hardness of Computing Circuit Complexity*, Theory of Computing 13, article 4, pp. 1–22, 2017, <https://doi.org/10.4086/toc.2017.v013a004> (CC BY): Theorem 4.1 and its proof, pp. 13–14, the same argument for MCSP under polynomial-time many-one reductions from sparse languages in NP.
