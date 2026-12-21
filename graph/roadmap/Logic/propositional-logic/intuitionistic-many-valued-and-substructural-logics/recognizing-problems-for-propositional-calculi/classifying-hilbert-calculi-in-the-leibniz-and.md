# Classifying Hilbert calculi in the Leibniz and Frege hierarchies is undecidable

No algorithm determines, for the logic of a finite consistent Hilbert calculus, its level in the Leibniz hierarchy or in the Frege hierarchy of abstract algebraic logic; for the Frege hierarchy this holds even among calculi defining finitely algebraizable logics.

**Theorem (Moraschini).** A *Hilbert calculus* in a finite propositional language consists of finitely many axioms and rules $\Gamma \vdash \varphi$ closed under substitution, and its *logic* is the substitution-invariant consequence relation it derives; the calculus is *consistent* if its logic does not derive every formula from the empty set. Then:

1. for every class $\mathsf K$ of the Leibniz hierarchy displayed in Figure 1 of the source (among them the protoalgebraic and the truth-equational logics, through the finitely regularly algebraizable logics), the problem of determining whether the logic of a given consistent finite Hilbert calculus in a finite language belongs to $\mathsf K$ is undecidable (Theorem 4.10 of the source);
2. for every level $\mathsf K$ of the Frege hierarchy (selfextensional, fully selfextensional, Fregean and fully Fregean logics), the problem of determining whether the logic of a given finite consistent Hilbert calculus in a finite language belongs to $\mathsf K$ is undecidable, and remains undecidable when restricted to calculi that determine a finitely algebraizable logic (Theorem 5.3).

Here a logic $L$ is *protoalgebraic* if it has a set $\rho(x, y)$ of formulas with $\vdash_L \rho(x, x)$ and $x, \rho(x, y) \vdash_L y$, and *selfextensional* if interderivability $\dashv\vdash_L$ is a congruence on the formula algebra; truth-equationality is a separate condition, and the other classes of Figure 1 are defined in the source.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The Hilbert calculus attached to a Diophantine equation](diophantine-hilbert-calculus.md)
- [The Diophantine Hilbert calculus is consistent](diophantine-calculus-consistency.md)
- [The Hilbert calculus attached to a one-variable identity](one-variable-identity-hilbert-calculus.md)

## Expansion

*Leibniz hierarchy.* The rule list gives an effective finite construction of $L(p)$, and Corollary 4.9 supplies consistency for every input. The remaining equivalence (Theorem 4.8) identifies integer solvability of $p\approx 0$ with each of finite regular algebraizability, protoalgebraicity, and implicit definability of truth in the reduced models of $L(p)$. The positive implication uses the finite commutative-ring axiomatization (Theorem 4.6), not just its rule list. For every class $\mathsf K$ containing the finitely regularly algebraizable logics and contained either in the protoalgebraic logics or in the logics with implicitly definable truth in reduced models, this equivalence gives $L(p)\in\mathsf K$ exactly when $p\approx 0$ has an integer solution. The hierarchy inclusions and the resulting reduction from Hilbert’s tenth problem give Theorem 4.10.

*Frege hierarchy.* Definition 5.1 supplies the effective finite construction of $L(\alpha,\beta)$ from a finite identity basis in a finite signature and a one-variable identity. The remaining steps are to establish finite algebraizability via the syntactic criterion of Theorem 3.2 and to establish the two directions of the classification equivalence in Theorem 5.2: validity in the variety gives full Fregeanity, and selfextensionality forces validity. Every level of the Frege hierarchy contains the fully Fregean logics and is contained in the selfextensional logics, so the equivalence applies at all four levels. Theorem 5.3 also uses consistency of the constructed calculus for every relation-algebra input, whether the identity is valid or invalid, and the undecidability of one-variable validity in the finitely based, finite-type variety of relation algebras (Tarski and Givant, Section 8.5(viii), as cited by Moraschini).

## Sources

- T. Moraschini, "A computational glimpse at the Leibniz and Frege hierarchies", *Annals of Pure and Applied Logic* 169(1):1–20, 2018, <https://doi.org/10.1016/j.apal.2017.07.003>; numbers from arXiv:1908.00922v1, <https://arxiv.org/abs/1908.00922v1>: Section 3 (protoalgebraic and selfextensional logics, Figures 1 and 2), Theorems 4.8 and 4.10, Corollary 4.9, Theorems 5.2 and 5.3.
