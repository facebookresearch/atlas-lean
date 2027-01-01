# Emptiness is undecidable for two-way deterministic machines with two reversal-bounded counters

There is no algorithm that decides, given a machine $M$ in $2\mathrm{DCM}(2)$, whether $L(M)=\emptyset$. Here $2\mathrm{DCM}(k)$ is the class of [two-way deterministic finite automata](../checking-stack-automata-with-counters/two-dcm.md) with end-markers on both sides of the input and $k$ counters, given with a number $l$ such that a computation accepts only if each counter changes at most $l$ times between increasing and decreasing. This remains true for machines given together with distinct letters $a_1,\dots,a_m$ such that $L(M)\subseteq a_1^*a_2^*\cdots a_m^*$.

More precisely, from an input $\varepsilon$ of [the simpler Hilbert's tenth problem](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md) with variables $u_1,\dots,u_m$ one can compute such a machine $M_\varepsilon$ with

$$
L(M_\varepsilon)=\{a_1^{n_1}a_2^{n_2}\cdots a_m^{n_m}:u_j\mapsto n_j\text{ is a solution of }\varepsilon\text{ over }\mathbb N\}.
$$

## Depends on

- [Two DCM](../checking-stack-automata-with-counters/two-dcm.md) and [Checking stack automata with reversal-bounded counters](../checking-stack-automata-with-counters/checking-stack-automata-with-reversal-bounded.md), for two-way deterministic counter machines and the bound on reversals
- [The simpler Hilbert's tenth problem SHTP](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP is undecidable](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)

## Expansion

Find the locator of this result in the work of Ibarra to which the cited paper credits it. The listed prerequisites suffice for the proof.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; in the numbering of arXiv:1903.03018v1, Corollary 12 and its proof (not read; unverified), which uses this result and credits it to Ibarra.
- The construction and the proof are derived here.
