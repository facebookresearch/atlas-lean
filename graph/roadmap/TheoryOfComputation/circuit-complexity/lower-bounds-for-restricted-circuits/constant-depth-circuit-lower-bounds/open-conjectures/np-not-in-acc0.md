# NP not in ACC^0

It is conjectured that $\mathsf{NP}$ is not contained in $\mathsf{ACC}^0$, the class of languages with polynomial-size, constant-depth circuit families using unbounded fan-in AND, OR and MOD-$m$ gates for a fixed $m$; Williams separated $\mathsf{NEXP}$, and Murray and Williams $\mathsf{NQP}$, from $\mathsf{ACC}^0$, but not $\mathsf{NP}$.

For an integer $m \ge 2$, an $\mathsf{AC}^0[m]$ family $(C_n)$ has, for some constants $d$ and $k$, circuits on $n$ inputs with at most $n^k$ gates and depth at most $d$, built from negations and unbounded fan-in $\wedge$, $\vee$ and $\mathrm{MOD}_m$ gates, where $\mathrm{MOD}_m(y_1, \dots, y_r) = 1$ exactly when $\sum_i y_i \not\equiv 0 \pmod m$. No uniformity is required. A language is in [$\mathsf{ACC}^0$](../../../../complexity-classes/time-and-space-complexity-classes/acc0.md) when it is decided by an $\mathsf{AC}^0[m]$ family for some single $m$.

**Conjecture.** $\mathsf{NP} \not\subseteq \mathsf{ACC}^0$; that is, for every $m \ge 2$ some language in $\mathsf{NP}$ has no polynomial-size constant-depth $\mathsf{AC}^0[m]$ family.

For $m$ a prime power the analogous statement is known, even for explicit functions in $\mathsf{P}$, by the Razborov-Smolensky method; the first open case is $m = 6$. Whether the majority function lies in $\mathsf{AC}^0[6]$ is open as well.

## Depends on

- [The class $\mathsf{ACC}^0$](../../../../complexity-classes/time-and-space-complexity-classes/acc0.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

A proof is a language in $\mathsf{NP}$ with a superpolynomial lower bound for $\mathsf{AC}^0[m]$ circuits of every constant depth and every modulus $m$; the algorithmic method would give it from sufficiently fast satisfiability algorithms for $\mathsf{ACC}^0$ circuits combined with stronger easy-witness results. A negative answer is a proof that $\mathsf{NP} \subseteq \mathsf{ACC}^0$, for example an $\mathsf{ACC}^0$ family for SAT: SAT is $\mathsf{NP}$-complete under $\mathsf{AC}^0$ reductions (the Cook-Levin construction is computed by constant-depth circuits), and $\mathsf{ACC}^0$ is closed under $\mathsf{AC}^0$ reductions. Completeness under general polynomial-time reductions would not suffice.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Williams proved $\mathsf{NEXP} \not\subseteq \mathsf{ACC}^0$ ([page](../../../williams-nexp-not-in-acc0.md)) by combining a nontrivial satisfiability algorithm for $\mathsf{ACC}^0$ circuits with the nondeterministic time hierarchy; Murray and Williams extended this to $\mathsf{NQP} = \mathsf{NTIME}[n^{\mathrm{polylog}(n)}]$ ([page](../../../algorithmic-method-nqp-and-almost-everywhere-bounds/murray-williams-nqp-acc.md)). For distinct primes $p$ and $q$, Smolensky's theorem separates $\mathrm{MOD}_q$ from $\mathsf{AC}^0[p]$ ([page](../smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)).

## Sources

- R. Williams, "Nonuniform ACC circuit lower bounds", *Journal of the ACM* 61(1) (2014) 2:1-2:32, [doi:10.1145/2559903](https://doi.org/10.1145/2559903).
- C. Murray, R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", *STOC 2018*, 890-901, [doi:10.1145/3188745.3188910](https://doi.org/10.1145/3188745.3188910).
- R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity", *STOC 1987*, 77-82, [doi:10.1145/28395.28404](https://doi.org/10.1145/28395.28404).
- M. Agrawal, E. Allender, S. Rudich, "Reductions in circuit complexity: an isomorphism theorem and a gap theorem", *Journal of Computer and System Sciences* (1998), [doi:10.1006/jcss.1998.1583](https://doi.org/10.1006/jcss.1998.1583). Completeness for NP under AC0 reductions.
- S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press (2009), [doi:10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).
