# Truth-table hardness of MOCSP separates EXP from NP ∩ P/poly

If every language in $\mathrm{NP}$ has a deterministic polynomial-time truth-table reduction to MOCSP, then

$$
\mathrm{EXP}\ne \mathrm{NP}\cap\mathrm{P/poly}.
$$

The intersection consists of the languages that are in $\mathrm{NP}$ and have polynomial-size circuit families.

## Depends on

- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [MOCSP: circuit minimization with an oracle truth table in the input](../mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial time with polynomial advice](../../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [Truth-table hardness and small circuits for EXP imply EXP = NEXP](small-circuits-collapse.md)
- [Nondeterministic exponential time is not contained in NP](nexp-not-contained-in-np.md)

## Sources

- Rahul Ilango, [“Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]”](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Appendix B, Theorem B.2, p. 34:26.
