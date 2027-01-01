# Uniform constant-depth reductions to oracle circuit minimization

Let $A$ be a language of bitstrings. Consider $M^A=\mathrm{MCSP}^A$ and $M^A=\mathrm{MKTP}^A$ separately. For the latter, use the source's test of each proposed symbol, including the end marker, by acceptance within the time bound, rather than the symbol-output convention of the linked definition.

Here $\mathrm{TC}^0$ uses polynomial-size, constant-depth threshold circuits. Hardness means that every language of the indicated class has a many-one reduction. Uniform $\mathrm{AC}^0$ reductions use Dlogtime uniformity, not logspace uniformity. Write $\mathrm{SIZE}^A[\mathrm{poly}]$ for languages with polynomial-size circuit families using $A$-oracle gates. The targets are:

1. If $A$ is hard for the polynomial hierarchy under $\mathrm{P}/\mathrm{poly}$ reductions, then $M^A$ is not $\mathrm{TC}^0$-hard under uniform $\mathrm{AC}^0$ reductions.
2. This non-hardness holds for a standard complete oracle for $\oplus\mathrm{P}$, the class defined by an odd number of accepting paths of a nondeterministic polynomial-time machine.
3. If $M^A$ is $\mathrm{TC}^0$-hard under uniform $\mathrm{AC}^0$ reductions, then $\mathrm{NP}^A\not\subseteq\mathrm{SIZE}^A[\mathrm{poly}]$.

## Expansion

- The passage from uniform $\mathrm{AC}^0$ hardness for a class closed under $\mathrm{TC}^0$ reductions to length-increasing $\mathrm{NC}^0$ reductions with a Dlogtime-uniform $\mathrm{AC}^0$ direct connection language, including the hardness form of Lemma 21. Here $\mathrm{NC}^0$ has bounded fan-in and constant depth.
- The $2^{\Omega(\sqrt m)}$ size lower bound for depth-three circuits computing parity on $m$ bits.
- The linear-time hierarchy bound for an output bit of a uniform reduction on a succinct input.
- The almost-everywhere exponential size lower bound against $A$-oracle circuits for a language in the linear-time hierarchy.
- The randomized reduction from the polynomial hierarchy to parity satisfiability and its nonuniform polynomial-size version.

## Depends on

- [Oracle circuit minimization MCSP^A and MKTP^A](oracle-circuit-minimization-mcsp-a.md)
- [Oracle circuits and local circuit classes](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)
- [The polynomial hierarchy](../../../complexity-classes/time-and-space-complexity-classes/ph.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The class $\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [NP relative to an oracle](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md)

## Proof depends on

- [Oracle-succinct presentation of a language](oracle-succinct-presentation-of-a-language.md)
- [Depth-d circuit size of parity](../../lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/depth-d-circuit-size-of-parity.md)
- [Randomized reduction from the polynomial hierarchy to parity satisfiability](../../../counting-complexity/randomized-reduction-from-ph-to-parity-sat.md)

## Background

- [Log-space uniform circuit families](../../../complexity-classes/time-and-space-complexity-classes/uniform-circuit-family.md): a different uniformity condition.

## Sources

- Eric Allender, Dhiraj Holden and Valentine Kabanets, *The Minimum Oracle Circuit Size Problem*, STACS 2015, LIPIcs 30, §2, Definitions 1–3 and the transfer statement, p. 25; §2.2, Proposition 10 and proof, p. 27; §3.2, Theorem 20, Lemma 21, Claim 22 and Corollaries 23 and 24, pp. 29–30, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.21/LIPIcs.STACS.2015.21.pdf>.
- Manindra Agrawal, *The isomorphism conjecture for constant depth reductions*, Journal of Computer and System Sciences 77(1) (2011), Theorems 5.1 and 6.2 (not read; unverified). The hardness extension is reported in the proof of Lemma 21 above.
- Eric Allender and Vivek Gore, *On strong separations from $\mathrm{AC}^0$*, DIMACS Series 13 (1993), Proposition 5 (not read; unverified). The unary characterization is cited in the proof of Proposition 10 above.
