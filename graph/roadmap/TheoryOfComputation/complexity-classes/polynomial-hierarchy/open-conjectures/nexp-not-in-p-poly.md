# NEXP versus P/poly: superpolynomial circuit lower bounds for NEXP

Does nondeterministic exponential time require superpolynomial-size Boolean circuits? The conjecture states $\mathsf{NEXP} \not\subseteq \mathsf{P/poly}$: some language decidable in nondeterministic time $2^{n^{O(1)}}$ has no polynomial-size circuit family.

$\mathsf{NEXP} = \bigcup_{c \ge 1} \mathrm{NTIME}(2^{n^c})$, for nondeterministic multitape Turing machines. $\mathsf{P/poly}$ is the class of languages decided by non-uniform families of Boolean circuits over $\wedge$, $\vee$ of fan-in at most $2$ and $\neg$ whose size is bounded by a polynomial in the number $n$ of inputs.

**Conjecture.** $\mathsf{NEXP} \not\subseteq \mathsf{P/poly}$.

Because $\mathsf{NP} \subseteq \mathsf{NEXP}$, this is implied by $\mathsf{NP} \not\subseteq \mathsf{P/poly}$; it is a weaker, and so in principle more accessible, circuit lower bound.

## Depends on

- [The complexity class NEXP](../../time-and-space-complexity-classes/nexp.md)
- [Polynomial time with polynomial advice](../../time-and-space-complexity-classes/ppoly.md)

## Proof depends on

None.

## What would settle it

- A proof of the conjecture: a language in $\mathsf{NEXP}$ shown to need circuits of superpolynomial size. Impagliazzo, Kabanets and Wigderson show that $\mathsf{NEXP} \subseteq \mathsf{P/poly}$ implies $\mathsf{NEXP} = \mathsf{MA}$. Hence $\mathsf{MA} = \mathsf{NP}$ would prove the conjecture: together with $\mathsf{NEXP} \subseteq \mathsf{P/poly}$ it would give $\mathsf{NEXP} = \mathsf{NP}$, contradicting the nondeterministic time hierarchy theorem.
- A refutation: polynomial-size circuits for an $\mathsf{NEXP}$-complete language, such as succinct circuit satisfiability.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Known lower bounds stop just above $\mathsf{NEXP}$ or below $\mathsf{P/poly}$: $\mathsf{MA}_{\mathsf{EXP}} \not\subseteq \mathsf{P/poly}$ (Buhrman, Fortnow and Thierauf), $\mathsf{NEXP}^{\mathsf{NP}} \not\subseteq \mathsf{P/poly}$ (Kannan), and $\mathsf{NEXP}$ is not contained in non-uniform $\mathsf{ACC}^0$ of polynomial size (Williams, see [Williams: NEXP is not computed by ACC0 circuits with a layer of threshold gates](../../../circuit-complexity/algorithmic-method-nqp-and-almost-everywhere-bounds/williams-acc-thr.md)), extended to nondeterministic quasi-polynomial time by Murray and Williams.

## Sources

- R. Impagliazzo, V. Kabanets and A. Wigderson, "In search of an easy witness: exponential time vs. probabilistic polynomial time", *Journal of Computer and System Sciences* 65(4) (2002), 672–694, https://doi.org/10.1016/S0022-0000(02)00024-7.
- R. Kannan, "Circuit-size lower bounds and non-reducibility to sparse sets", *Information and Control* 55(1–3) (1982), 40–56, https://doi.org/10.1016/S0019-9958(82)90382-5.
- H. Buhrman, L. Fortnow and T. Thierauf, "Nonrelativizing separations", *Proceedings of the 13th Annual IEEE Conference on Computational Complexity (CCC 1998)*, 8–12, https://doi.org/10.1109/CCC.1998.694585.
- R. Williams, "Nonuniform ACC circuit lower bounds", *Journal of the ACM* 61(1) (2014), Article 2, https://doi.org/10.1145/2559903.
- C. D. Murray and R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", *Proceedings of the 50th Annual ACM Symposium on Theory of Computing (STOC 2018)*, 890–901, https://doi.org/10.1145/3188745.3188910.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
