# Existence of optimal and p-optimal propositional proof systems

Is there a propositional proof system that simulates every propositional proof system with at most polynomial increase in proof length, or one that p-simulates every such system? Krajíček and Pudlák showed that there exists an optimal system if $\mathrm{NE} = \mathrm{coNE}$, and a p-optimal one if $\mathrm{E} = \mathrm{NE}$.

Fix a standard encoding of propositional formulas over a finite alphabet, and let $\mathrm{TAUT}$ be the set of codes of tautologies. A *propositional proof system* (Cook–Reckhow) is a polynomial-time computable function $P : \Sigma^* \to \mathrm{TAUT}$ from words over a finite alphabet $\Sigma$ onto $\mathrm{TAUT}$; a word $\pi$ with $P(\pi) = \tau$ is a $P$-proof of $\tau$. For proof systems $P, Q$:

- $P$ *simulates* $Q$ if there is a polynomial $p$ such that every $\tau$ with a $Q$-proof $\pi$ has a $P$-proof $\rho$ with $|\rho| \le p(|\pi|)$;
- $P$ *p-simulates* $Q$ if moreover some polynomial-time function maps every $Q$-proof $\pi$ to such a $P$-proof $\rho$ of the same formula.

$P$ is *optimal* if it simulates every propositional proof system, and *p-optimal* if it p-simulates every propositional proof system. Lengths are measured in symbols of the respective alphabets.

**Open questions (Krajíček–Pudlák).**

1. Does there exist an optimal propositional proof system?
2. Does there exist a p-optimal propositional proof system?

A p-optimal system is optimal, so a positive answer to the second question gives a positive answer to the first.

## Depends on

- [Cook–Reckhow propositional proof systems](../../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Optimal and p-optimal propositional proof systems](../optimal-proof-systems-and-incompleteness/optimal-and-p-optimal-proof-systems.md)

## Proof depends on

- [Krajíček–Pudlák criterion for optimal and $p$-optimal proof systems](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/krajicek-pudlak-optimal-proof-systems.md)

## What would settle it

Exhibiting an optimal (respectively p-optimal) proof system answers the corresponding question positively; by the Krajíček–Pudlák criterion, a proof of $\mathrm{NE} = \mathrm{coNE}$ (respectively $\mathrm{E} = \mathrm{NE}$) would do so. A proof that no optimal system exists implies $\mathrm{NE} \ne \mathrm{coNE}$, hence $\mathrm{NP} \ne \mathrm{coNP}$ by padding, so a negative answer to either question would separate complexity classes. Krajíček and Pudlák also showed that a p-optimal proof system exists if and only if $\mathrm{TAUT}$ has an almost optimal deterministic algorithm, which gives an equivalent algorithmic target.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Sufficient conditions are the Krajíček–Pudlák collapses above; Köbler, Messner and Torán derived consequences of optimal proof systems for complete sets of promise classes, and Pudlák's survey discusses the problem among finite analogues of incompleteness. Neither existence nor non-existence is known.

## Sources

- J. Krajíček and P. Pudlák, "Propositional proof systems, the consistency of first order theories and the complexity of computations", *The Journal of Symbolic Logic* 54 (1989), 1063–1079, https://doi.org/10.2307/2274765.
- S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems", *The Journal of Symbolic Logic* 44 (1979), 36–50.
- J. Köbler, J. Messner and J. Torán, "Optimal proof systems imply complete sets for promise classes", *Information and Computation* 184 (2003).
- P. Pudlák, "Incompleteness in the finite domain", *The Bulletin of Symbolic Logic* 23 (2017).
