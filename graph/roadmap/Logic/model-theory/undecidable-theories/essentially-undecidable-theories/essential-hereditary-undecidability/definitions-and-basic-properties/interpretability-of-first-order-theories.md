# Interpretability of first-order theories

Let $U$ and $V$ be recursively enumerable first-order theories in finite signatures $L_U$ and $L_V$, with sentence sets coded computably by natural numbers so that their axiom sets are [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md). Write $\mathfrak{id}_U$ for the finitely axiomatized theory of identity for $L_U$ (reflexivity, symmetry, transitivity, and congruence for every symbol of $L_U$).

A *translation* $\tau$ of $L_U$ into $L_V$ converts $L_U$ to a purely relational signature by the standard elimination of function and constant symbols and then assigns to each relational symbol and to equality a formula of $L_V$ so that $\tau$ commutes with the propositional connectives and translates quantifiers into $L_V$ with the following allowed features:

- finite dimension: each variable of $L_U$ may translate to a tuple of variables of $L_V$;
- definable domain relativization: translated quantifiers may range over a formula-definable domain in $L_V$;
- piecewise domains: the translated domain may be assembled from finitely many definable pieces of possibly different dimensions;
- definable congruence for equality: identity in $L_U$ may translate to a formula-definable equivalence relation rather than equality in $L_V$;
- optional parameters: $\tau$ may depend on a tuple of parameter variables $\vec{x}$ constrained by a definable parameter-domain formula $\alpha(\vec{x})$ of $L_V$.

For a parameter-free translation $\tau$, an *interpretation* of $U$ in $V$ is a triple $K = \langle U, \tau, V \rangle$ such that for every sentence $\varphi$ of $L_U$, if $U \vdash \varphi$ then $V \vdash \varphi^\tau$ (where $\vdash$ is classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md); in particular $V \vdash \mathfrak{id}_U^\tau$ because $\mathfrak{id}_U$ holds in predicate logic). When $\tau$ has parameters with parameter domain $\alpha(\vec{x})$, the condition is that $V \vdash \exists \vec{x}\, \alpha(\vec{x})$ and that for every sentence $\varphi$ of $L_U$, if $U \vdash \varphi$ then $V \vdash \forall \vec{x}\, (\alpha(\vec{x}) \to \varphi^{\tau, \vec{x}})$.

Write $K : U \lhd V$ when $K$ is an interpretation of $U$ in $V$, write $U \lhd V$ (equivalently $V \rhd U$, read "$V$ interprets $U$") when some $K : U \lhd V$ exists, and write $U \bowtie V$ when both $U \lhd V$ and $V \lhd U$.

In the zero-parameter case, $\alpha$ is omitted and the parametric condition reduces to the parameter-free one. The definition imposes no consistency restriction on $U$ or $V$.

## Remarks

The source's claims beyond the statement above. Visser notes that identity translations, compositions of translations, and disjunctive translations $\tau \langle \varphi \rangle \nu$ (with domain $(\varphi \wedge \delta_\tau(\vec{x})) \vee (\neg \varphi \wedge \delta_\nu(\vec{x}))$ in the non-piecewise same-dimension case) can be defined, and refers to Visser (2017) (not read; unverified) for the full technical development of translations (Section 2.1, p. 531). For finitely axiomatized $U$ with single axiom $\alpha_U$ including $\mathfrak{id}_U$, Visser notes in Appendix A.1 (p. 558) that parametric interpretability is equivalent to $V \vdash \exists \vec{p}\, \alpha_U^{\tau, \vec{p}}$.

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.1, pp. 530–531 and footnote 2, and Appendix A.1, p. 558.
- A. Visser, "On Q", *Soft Computing* 21(1):39–56, 2017, <https://doi.org/10.1007/s00500-016-2341-5> (not read; unverified); cited through Visser (2024), Section 2.1, p. 531.
