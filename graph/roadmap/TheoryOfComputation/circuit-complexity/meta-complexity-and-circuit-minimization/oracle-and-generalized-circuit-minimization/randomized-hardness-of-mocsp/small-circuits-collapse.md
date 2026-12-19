# Truth-table hardness and small circuits for EXP imply EXP = NEXP

Suppose every language in $\mathrm{NP}$ has a deterministic polynomial-time truth-table reduction to MOCSP. If $\mathrm{EXP}\subseteq\mathrm{P/poly}$, then $\mathrm{EXP}=\mathrm{NEXP}$. The small-circuit hypothesis concerns every language decidable in deterministic exponential time.

## Expansion

Separate two steps of Proposition B.1 into proof prerequisites. One page should bound the number of **wires** needed by an oracle circuit computing the target truth table in each query of the padded reduction; the substring lemma counts ordinary Boolean **gates**. A second should show that enumerating the candidate oracle circuits up to the relevant wire threshold and testing them against the given target and oracle tables takes deterministic exponential time in the original, unpadded input length.

## Depends on

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial time with polynomial advice](../../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The complexity class NEXP](../../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Circuit complexity of a substring](substring-circuit-bound.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Appendix B, Proposition B.1, pp. 34:25–26.
