# NP-hardness of the Minimum Circuit Size Problem

Is the Minimum Circuit Size Problem NP-complete? The question asks whether every language in NP reduces in deterministic polynomial time to deciding, given the truth table of a Boolean function and a size bound $s$, whether some Boolean circuit of size at most $s$ computes that function.

An instance of $\mathrm{MCSP}$ is a pair $(T, s)$ where $T \in \{0,1\}^{2^m}$ for some $m \ge 0$ is the truth table of a function $f : \{0,1\}^m \to \{0,1\}$ and $s \in \mathbb{N}$ is written in binary; it is a yes-instance when some circuit over $\wedge$, $\vee$ of fan-in at most $2$ and $\neg$ with at most $s$ gates computes $f$. For $m = 0$ there are no variables, and each of the two constants counts as a circuit with no gates. The input length is $N = 2^m + O(1 + \log(1 + s))$, and $\mathrm{MCSP} \in \mathsf{NP}$.

**Question.** Is $\mathrm{MCSP}$ $\mathsf{NP}$-hard under deterministic polynomial-time many-one reductions, that is, is it $\mathsf{NP}$-complete?

Variants of the question replace the reductions by randomized, truth-table or Turing reductions, or the problem by Partial MCSP, Multi-output MCSP or formula and constant-depth versions.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

- A deterministic polynomial-time reduction from SAT to $\mathrm{MCSP}$ would settle it positively, and by Murray and Williams would imply $\mathsf{EXP} \ne \mathsf{ZPP}$ (see [Murray–Williams: NP-hardness of MCSP implies EXP ≠ NP ∩ P/poly and EXP ≠ ZPP](../../minimum-circuit-size-problem/murray-williams-consequences-of-mcsp-np-hardness.md)).
- A proof that no such reduction exists would imply $\mathsf{P} \ne \mathsf{NP}$, because if $\mathsf{P} = \mathsf{NP}$ every language in $\mathsf{P}$ with both a yes-instance and a no-instance is $\mathsf{NP}$-hard under polynomial-time many-one reductions.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Partial MCSP is $\mathsf{NP}$-hard under randomized reductions (Hirahara; see [Hirahara: Partial MCSP is NP-hard under randomized reductions](../../minimum-circuit-size-problem/hirahara-partial-mcsp-np-hard.md)), and so is Multi-output MCSP (Ilango, Loff and Oliveira; see [Ilango–Loff–Oliveira: Multi-output MCSP is NP-hard under randomized reductions](../../minimum-circuit-size-problem/multi-output-mcsp-np-hard.md)). Murray and Williams prove unconditionally that $\mathrm{MCSP}$ is not $\mathsf{NP}$-hard under polylogarithmic-time local reductions, and NP-hardness under truth-table reductions would give $\mathsf{EXP} \ne \mathsf{ZPP}$ (Hitchcock and Pavan; see [Truth-table NP-hardness of MCSP implies EXP is not ZPP](../barriers-to-np-hardness-of-mcsp/truth-table-np-hardness-of-mcsp-implies-exp-ne-zpp.md)).

## Sources

- V. Kabanets and J.-Y. Cai, "Circuit minimization problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC 2000)*, 73–79, https://doi.org/10.1145/335305.335314.
- C. D. Murray and R. Williams, "On the (non) NP-hardness of computing circuit complexity", *Theory of Computing* 13 (2017), Article 4, 1–22, https://doi.org/10.4086/toc.2017.v013a004.
- J. M. Hitchcock and A. Pavan, "On the NP-completeness of the minimum circuit size problem", *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, LIPIcs 45, 236–245, https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236.
- S. Hirahara, "NP-hardness of learning programs and partial MCSP", *63rd Annual Symposium on Foundations of Computer Science (FOCS 2022)*, 968–979, https://doi.org/10.1109/FOCS54457.2022.00095.
- R. Ilango, B. Loff and I. C. Oliveira, "NP-hardness of circuit minimization for multi-output functions", *35th Computational Complexity Conference (CCC 2020)*, LIPIcs 169, Article 22, https://doi.org/10.4230/LIPIcs.CCC.2020.22.
