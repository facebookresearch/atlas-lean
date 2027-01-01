# Classifying Hilbert calculi in the Leibniz and Frege hierarchies is undecidable

No algorithm determines, for the logic of a finite consistent Hilbert calculus, its level in the Leibniz hierarchy or in the Frege hierarchy of abstract algebraic logic; for the Frege hierarchy this holds even among calculi defining finitely algebraizable logics.

**Theorem (Moraschini).** A *Hilbert calculus* in a finite propositional language consists of finitely many axioms and rules $\Gamma \vdash \varphi$ closed under substitution, and its *logic* is the substitution-invariant consequence relation it derives; the calculus is *consistent* if its logic does not derive every formula from the empty set. Then:

1. for every class $\mathsf K$ of the Leibniz hierarchy displayed in Figure 1 of the source (among them the protoalgebraic and the truth-equational logics, through the finitely regularly algebraizable logics), the problem of determining whether the logic of a given consistent finite Hilbert calculus in a finite language belongs to $\mathsf K$ is undecidable (Theorem 4.10 of the source);
2. for every level $\mathsf K$ of the Frege hierarchy (selfextensional, fully selfextensional, Fregean and fully Fregean logics), the problem of determining whether the logic of a given finite consistent Hilbert calculus in a finite language belongs to $\mathsf K$ is undecidable, and remains undecidable when restricted to calculi that determine a finitely algebraizable logic (Theorem 5.3).

Here a logic $L$ is *protoalgebraic* if it has a set $\rho(x, y)$ of formulas with $\vdash_L \rho(x, x)$ and $x, \rho(x, y) \vdash_L y$, and *selfextensional* if interderivability $\dashv\vdash_L$ is a congruence on the formula algebra; truth-equationality is a separate condition, and the other classes of Figure 1 are defined in the source.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting set is recognizable](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-halting-set.md)
- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Lagrange's four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)
- [The Hilbert calculus attached to a Diophantine equation](diophantine-hilbert-calculus.md)
- [The Diophantine Hilbert calculus is consistent](diophantine-calculus-consistency.md)
- [The Hilbert calculus attached to a one-variable identity](one-variable-identity-hilbert-calculus.md)
- [Many-one reduction by precomposition with a computable map](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-mk.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- The finite Hilbert axiomatization of commutative rings (Theorem 4.6).
- The equivalences between integer solvability, finite regular algebraizability, protoalgebraicity and implicit definability of truth in reduced models for $L(p)$ (Theorem 4.8).
- The inclusions among the Leibniz classes in Figure 1.
- The syntactic criterion for finite algebraizability (Theorem 3.2).
- A finite identity basis for relation algebras in a finite signature.
- Finite algebraizability of $L(\alpha,\beta)$ and its consistency on all relation-algebra inputs.
- The equivalences between one-variable validity, full Fregeanity and selfextensionality for $L(\alpha,\beta)$ (Theorem 5.2).
- The inclusions among the four Frege classes in Figure 2.
- Undecidability of one-variable validity in the variety of relation algebras (Tarski and Givant, Section 8.5(viii), as cited by Moraschini).

## Sources

- T. Moraschini, "A computational glimpse at the Leibniz and Frege hierarchies", *Annals of Pure and Applied Logic* 169(1):1–20, 2018, <https://doi.org/10.1016/j.apal.2017.07.003>; numbers from arXiv:1908.00922v1, <https://arxiv.org/abs/1908.00922v1>: Section 3 (protoalgebraic and selfextensional logics, Figures 1 and 2), Theorems 4.8 and 4.10, Corollary 4.9, Theorems 5.2 and 5.3.
