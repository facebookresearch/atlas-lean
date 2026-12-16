# Korec's small universal register machines U_22 and U_20

Using only increment, conditional decrement-and-jump, and halt instructions, Korec constructed a strongly universal register machine $U_{22}$ with $8$ registers and $22$ non-halting instructions and a universal in the sense of Korec (1996, Section 2) register machine $U_{20}$ with $7$ registers and $20$ non-halting instructions.

**Theorem (Korec).** Over the minimal deterministic register-machine instruction set $\{\mathrm{ADD}(r),\ \mathrm{SUB}(r, k, \ell),\ \mathrm{HALT}\}$:

1. *Strongly universal machine $U_{22}$:* There exists a strongly universal register machine $U_{22}$ having $8$ registers ($R_0, \dots, R_7$) and $22$ non-halting instructions (plus $\mathrm{HALT}$, equivalently $13$ generalized $\mathrm{SUB}$-instructions with inline $\mathrm{ADD}$ blocks in the Alhazov–Freund compact form) that computes $\phi_e(x)$ in register $R_0$ from program code $g(e)$ in $R_1$ and unencoded input $x$ in $R_2$ for every unary partial computable function $\phi_e$.
2. *Machine $U_{20}$, universal in the sense of Korec (1996, Section 2):* Eliminating register $R_3$ and simplifying the simulation block (dropping the separate unencoded output-transfer instruction $q_{25}$ and adjusting $q_{20}, q_{23}, q_{27}$) yields Korec's universal in the sense of Korec (1996, Section 2) register machine $U_{20}$ having $7$ registers and $20$ non-halting instructions (plus $\mathrm{HALT}$).

Applying Minsky's prime-exponent reduction to $U_{22}$ or $U_{20}$ yields small universal in the sense of Korec (1996, Section 2) $2$-register machines (as optimized by Alhazov and Freund 2015, Section 3.2).

## Depends on

- [Korec's register machine model and program-size measures](korec-register-machine-model-and-size-measures.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Proof depends on

- [Korec's register machine model and program-size measures](korec-register-machine-model-and-size-measures.md)
- [Minsky's prime-exponent simulation of k-counter machines by two-counter machines](../tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)
- [Simulation of 2-tag systems by three-counter and two-counter machines](../tag-and-counter-universality/two-tag-to-two-counter-simulation.md)

## Sources

- I. Korec, "Small universal register machines", *Theoretical Computer Science* 168(2):267–301, 1996, [doi:10.1016/S0304-3975(96)00080-1](https://doi.org/10.1016/S0304-3975(96)00080-1) (Sections 3–5: explicit constructions and correctness proofs of $U_{22}$ and $U_{20}$).
- A. Alhazov and R. Freund, "Variants of small universal P systems with catalysts", *Fundamenta Informaticae* 138(1–2):227–250, 2015, [doi:10.3233/FI-2015-1209](https://doi.org/10.3233/FI-2015-1209) (Section 3.1, Figure 1, pp. 235–236: explicit rule listings of Korec's $8$-register $U_{22}$ and $7$-register $U_{20}$, and Section 3.2: optimized $2$-register Minsky reductions).
