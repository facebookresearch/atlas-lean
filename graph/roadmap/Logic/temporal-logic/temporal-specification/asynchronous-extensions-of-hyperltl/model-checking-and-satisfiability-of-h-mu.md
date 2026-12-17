# Model checking and satisfiability of H_μ are Σ¹₂-hard

For the fixpoint calculus H_μ of asynchronous hyperproperties, both model checking against a finite Kripke structure and satisfiability are hard for the level Σ¹₂ of the analytical hierarchy, so neither problem is arithmetical, let alone decidable.

**Theorem (Gutsfeld, Müller-Olm and Ohrem).** For the logic [$H_\mu$](the-fixpoint-calculus-h-mu.md):

1. model checking closed $H_\mu$ formulas against finite Kripke structures is $\Sigma^1_2$-hard (Theorem 5.3);
2. the satisfiability problem for $H_\mu$ is $\Sigma^1_2$-hard (Theorem 5.4).

Here $\Sigma^1_2$ is the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$ followed by a block of universal ones, and a problem is $\Sigma^1_2$-hard if every $\Sigma^1_2$ set many-one reduces to it by a computable function.

Both problems are therefore not arithmetical, and no approximation procedure that enumerates the positive or the negative instances exists. As a remedy, the source defines $k$-synchronous and $k$-context-bounded semantics, which under-approximate the full semantics and yield decidable model checking and satisfiability for fragments, with exact complexity bounds; for instance, satisfiability of the existential and universal fragments is PSPACE-complete in the synchronous case (Theorem 7.1). Existential quantifiers alone already suffice for the hardness of satisfiability, since an alternating asynchronous parity automaton is non-empty exactly when an existential formula built from it is satisfiable.

## Depends on


- [The fixpoint calculus H_μ for asynchronous hyperproperties](the-fixpoint-calculus-h-mu.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on


- [Alternating asynchronous parity automata with holes](aapa-with-holes.md)
- [Equivalence of an AAPA and an H_μ formula over a Kripke structure](aapa-kripke-equivalence.md)
- [A formula for one asynchronous transition into holes](local-aapa-transition-formula.md)

## Expansion

The [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) supplies the levels. Its pages on hardness and completeness use reductions by computable injections. On this page, hardness is under computable many-one reductions, as stated above, and a complete set is a hard set that belongs to the class. The [AAPA definition](aapa-with-holes.md) supplies the run semantics in which each transition advances just one tape. The proof requires effective AAPA closure under union, intersection and complement, and an effective simulation of two-tape Büchi automata by AAPA.

A two-tape Büchi automaton $\mathcal T$ has a finite state set, an initial state, a set of accepting states, two finite alphabets, and finitely many transitions labeled by pairs of finite words over the respective alphabets, possibly empty. Its relation $R(\mathcal T)$ consists of pairs obtained by concatenating the labels on each tape along an infinite run from the initial state that visits accepting states infinitely often. Both concatenations must be infinite. The hardness argument requires the $\Pi^1_2$-completeness of inclusion of these relations and the corresponding $\Sigma^1_2$-completeness of non-inclusion (Proposition A.1, citing Finkel and Lecomte). The reduction in Appendix A.1 constructs an AAPA for $R(\mathcal T)\cap\overline{R(\mathcal T')}$, with complement taken over pairs of infinite words on the two tapes. This maps non-inclusion to nonemptiness; with emptiness as the yes predicate, the same construction reverses the answer.

The [fixed-structure equivalence](aapa-kripke-equivalence.md) specifies what both translations of Theorem 5.2 must preserve. The [local transition formula](local-aapa-transition-formula.md) supplies the one-step base case of the automaton-to-formula direction. The remaining proof steps are the full effective translations in both directions, including the correspondence between parity priorities and fixpoints, and the final reductions. These reductions must show that existentially closing the translated formula tests AAPA nonemptiness both by model checking on a finite Kripke structure representing all input words and by satisfiability over a nonempty set of traces (Theorems 5.3 and 5.4, respectively).

## Sources

- J. O. Gutsfeld, M. Müller-Olm and C. Ohrem, "Automata and fixpoints for asynchronous hyperproperties", *Proceedings of the ACM on Programming Languages* 5(POPL), pp. 1–29, 2021, doi:[10.1145/3434319](https://doi.org/10.1145/3434319), whose abstract states that these decision problems are not even arithmetical; read in arXiv:2010.11605v1 ([arXiv](https://arxiv.org/abs/2010.11605v1)), whose numbering is used: Theorem 3.7 ($\Sigma^1_2$-hardness of AAPA emptiness) with its proof and Proposition A.2 in the appendix, Theorem 5.2 (equivalence of AAPA and $H_\mu$), Theorems 5.3 and 5.4 in Section 5.3, and Theorem 7.1 in Section 7.
- O. Finkel and D. Lecomte, "Decision problems for Turing machines", *Information Processing Letters* 109(23–24), pp. 1223–1226, 2009, doi:[10.1016/j.ipl.2009.09.002](https://doi.org/10.1016/j.ipl.2009.09.002), cited by the source (Proposition A.1) for the $\Pi^1_2$-completeness of inclusion of two-tape Büchi automata.
