# Parametric honest or natural Turing NP-hardness of MCSP implies E is not in P/poly

If MCSP is NP-hard under parametric honest Turing reductions, or under natural Turing reductions, then E has no polynomial-size circuits. Unconditionally, MKtP is not hard for E under parametric honest Turing reductions.

**Theorem (Saks–Santhanam).**

1. If MCSP is NP-hard under parametric honest polynomial-time Turing reductions, then $\mathrm{E}\not\subseteq\mathrm{SIZE}(\mathrm{poly})$.
2. If MCSP is NP-hard under natural polynomial-time Turing reductions, then $\mathrm{E}\not\subseteq\mathrm{SIZE}(\mathrm{poly})$.
3. MKtP is not hard for E under parametric honest polynomial-time Turing reductions.

Every language in P reduces to MCSP under parametric honest Turing reductions, so item 1 must use that the source language is NP-hard. These were the first consequences of NP-hardness of MCSP under general polynomial-time Turing reductions, restricted only in their parameters; Hitchcock and Pavan had earlier treated truth-table reductions and Turing reductions with polylogarithmically many queries ([Truth-table NP-hardness of MCSP implies EXP is not ZPP](truth-table-np-hardness-of-mcsp-implies-exp-ne-zpp.md)).

## Expansion

- The equivalence between polynomial advice in polynomial time and polynomial-size Boolean circuit families
- Meyer's Karp–Lipton theorem for E (Saks–Santhanam, proof of Lemma 9)
- The implication $\mathrm{E}\subseteq\mathrm{P}\Rightarrow\mathrm{EXP}\subseteq\mathrm{P}$
- The Gutfreund–Shaltiel–Ta-Shma theorem on polynomial-time refuters for SAT
- A tally set in $\mathrm{E}$ but not in $\mathrm{P}$ (Saks–Santhanam, proof of Theorem 7)
- The $O(\log n)$ bound on $Kt$ for strings in a list computable in polynomial time from $0^n$
- Saks–Santhanam Propositions 3 and 4, used in the proof of Lemma 9: robustly-often simulation of $\Sigma_2^p$ from SAT (a parameterized form of Fortnow–Santhanam Theorem 12), and $\mathrm{E}$ is not robustly often in $\mathrm{DTIME}(T)$ for time-constructible $T = o(2^n)$
- Circuit size of substrings of a truth table (Murray–Williams, *Theory of Computing* Lemma 2.3, used in the proof of Saks–Santhanam Theorem 8)

## Depends on

- [Polynomial-time Turing (Cook) reduction](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md)
- [Natural and parametric honest reductions to MCSP](natural-and-parametric-honest-reductions-to-mcsp.md)
- [Minimum Circuit Size Problem and its gap version](../../minimum-circuit-size-problem/minimum-circuit-size-problems.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [The minimum Kt problem MKtP](../../../computability/kolmogorov-complexity/time-bounded-kolmogorov-complexity/the-minimum-kt-problem.md)
- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [SAT as a decision problem](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [Cook–Levin theorem: SAT is NP-complete](../../../np-completeness/cook-levin/cook-levin-sat-np-complete.md)
- [An NP-complete problem in P gives P = NP](../../../complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/p-eq-np.md)
- [If P = NP then the polynomial hierarchy collapses to P](../../../complexity-classes/polynomial-hierarchy/ph-collapses.md)
- [The class $\Sigma_k^p$](../../../complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [Deterministic time classes on multi-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [There is an EXP language outside P (time-hierarchy separation)](../../../computational-complexity/hierarchy-theorems-and-barriers/time-hierarchy-theorem/p-ne-exp.md)
- [$\mathsf{P}$-refuters](../../../computational-complexity/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/constructive-lower-bounds-and-refuters/is-prefuter.md)
- [Time-bounded Kolmogorov complexity K^t and Levin's Kt](../../../computability/kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md)
- [The logarithm grows more slowly than every positive power](../../../../Analysis/asymptotic-analysis/growth-rates-and-asymptotic-scales/logarithm-is-little-o-of-every-positive-power.md)

## Sources

- Michael Saks, Rahul Santhanam, "Circuit Lower Bounds from NP-Hardness of MCSP Under Turing Reductions", *Computational Complexity Conference (CCC)*, 2020, https://doi.org/10.4230/LIPIcs.CCC.2020.26 (Theorems 1, 2, 7, 8 and 10, Lemma 9).
