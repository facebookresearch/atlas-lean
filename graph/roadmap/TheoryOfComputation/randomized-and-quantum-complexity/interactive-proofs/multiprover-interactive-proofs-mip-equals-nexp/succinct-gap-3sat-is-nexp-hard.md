# Succinct gap 3SAT is $\mathrm{NEXP}$-hard

For a well-formed succinct 3SAT descriptor $(n,C)$, let $\operatorname{val}(n,C)$ be the largest fraction of the $2^n$ described clauses that can be satisfied by one assignment. For $\rho\in(0,1)$, succinct $\rho$-GAP 3SAT asks whether all described clauses are simultaneously satisfiable or $\operatorname{val}(n,C)\le\rho$, with no requirement on other inputs.

There is a constant $\rho\in(0,1)$ such that succinct $\rho$-GAP 3SAT is $\mathrm{NEXP}$-hard: every language in $\mathrm{NEXP}$ has a polynomial-time map to succinct descriptors that sends members to satisfiable formulas and non-members to formulas of value at most $\rho$.

## Expansion

Add a planned proof prerequisite for the local PCP-to-3CNF transformation used here. It should state, from a settled published source, how a constant-query verifier is converted one random string at a time into a bounded block of 3-clauses, preserving perfect completeness and losing only a constant factor in the rejection gap, with clause indices and variables computable in polynomial time from Meir's efficient verifier. The NP-level gap-3SAT theorem records the finite result but not this local succinct form.

## Depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Well-formed succinct 3SAT descriptors](../../../completeness-other-classes/succinct-3sat/s3-well-formed.md)
- [Succinct 3SAT](../../../completeness-other-classes/succinct-3sat/succinct-three-sat-dec.md)

## Proof depends on

- [$\mathrm{NEXP}$ has perfect-complete constant-query PCPs](nexp-has-perfect-complete-constant-query-pcps.md)

## Informally uses

- [Gap 3SAT is NP-hard](../../../pcp-and-inapproximability/pcp-constructions/gap-3sat-is-np-hard.md)

## Sources

- O. Meir, “Combinatorial PCPs with efficient verifiers”, *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science*, pp. 463–471, 2009; full version, ECCC TR11-104, Revision 3, Theorem 2.7, Corollary 2.13, Theorem 2.16 and its proof in Sections 4–8, [https://eccc.weizmann.ac.il/report/2011/104/revision/3](https://eccc.weizmann.ac.il/report/2011/104/revision/3).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 11.3, Equivalence of the two views; web draft of 2007-01-08, Section 18.2, proof of Theorem 18.13 and proof of Lemma 18.15, [https://theory.cs.princeton.edu/complexity/pcpchap.pdf](https://theory.cs.princeton.edu/complexity/pcpchap.pdf).
