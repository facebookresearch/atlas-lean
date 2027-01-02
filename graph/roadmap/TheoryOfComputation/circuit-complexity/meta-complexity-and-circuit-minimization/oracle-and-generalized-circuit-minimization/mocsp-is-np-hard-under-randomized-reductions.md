# Randomized reductions from NP to MOCSP

Ilango shows that [MOCSP](mocsp-circuit-minimization-with-an-input-oracle.md), circuit minimization with the oracle's truth table as part of the input, is NP-hard under randomized reductions. A deterministic polynomial-time truth-table reduction would [separate EXP from ZPP](truth-table-np-hardness-of-mocsp-implies-exp-ne-zpp.md).

**Theorem (Ilango).**

1. $\mathrm{NP} \le^{\mathrm{RP}}_m \mathrm{MOCSP}$: for every language $L$ in NP there is a randomized polynomial-time algorithm that maps each string $x$ to an instance of MOCSP, a yes-instance with certainty when $x \in L$ and a no-instance with probability at least $2/3$ over its random bits when $x \notin L$. So its only errors are yes-instances produced from strings outside $L$.
2. $\mathrm{NP} \le^{\mathrm{ZPP}}_T \mathrm{MOCSP}$: every language $L$ in NP is decided by a probabilistic polynomial-time oracle machine $M$ with oracle MOCSP such that on every input $x$ the machine either decides correctly whether $x \in L$ or gives no answer, the latter with probability at most $1/2$.

## Depends on

- [MOCSP: circuit minimization with an oracle truth table in the input](mocsp-circuit-minimization-with-an-input-oracle.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Polynomial-time Turing (Cook) reduction](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)

## Proof depends on

- [Oracle circuit size of a random lift of a Set Cover instance](set-cover-gap-for-oracle-circuit-size.md)
- [Lund–Yannakakis–Feige: Set Cover is NP-hard to approximate within every constant](../../../pcp-and-inapproximability/approximation-hardness-of-classical-problems/set-cover-hardness-of-approximation.md)

## Expansion

Item 2 still needs two pages: the search-to-decision reduction for Set Cover, and the ZPP Turing reduction from Set Cover to MOCSP that the source builds from it and from the reduction of item 1 (pp. 34:9, 34:16).

## Sources

- Rahul Ilango, *Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]*, 11th Innovations in Theoretical Computer Science Conference (ITCS 2020), Leibniz International Proceedings in Informatics (LIPIcs) 151, pp. 34:1–34:26, 2020, <https://doi.org/10.4230/LIPIcs.ITCS.2020.34> (CC BY 3.0): Theorem 1.1, p. 34:4; the reductions $\le^{\mathrm{RP}}_m$ and $\le^{\mathrm{ZPP}}_T$, §2, pp. 34:11–34:12; Definitions 2.4 and 2.5, p. 34:13; Corollaries 3.4 and 3.5 with the remarks around them, p. 34:16. The source uses the NP-hardness of approximating Set Cover within a factor $(1 - o(1)) \ln n$, which it credits to Dinur and Steurer (Theorem 2.6, p. 34:13).
