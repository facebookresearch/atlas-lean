# Monadic second-order consequence with one binary relation is undecidable

For sentences $\varphi, \psi$ of $\mathrm{MSO}(r)$ ([monadic second-order logic with one binary relation](monadic-second-order-logic-one-binary-relation.md)), there is no algorithm deciding whether $\varphi \models \psi$ over unrestricted structures with one binary relation.

## Depends on

- [Monadic second-order logic with one binary relation](monadic-second-order-logic-one-binary-relation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Three-variable logic with one binary relation is undecidable](../../../first-order-logic/undecidable-fragments-of-first-order-logic/calculus-of-relations/three-variable-logic-with-one-binary-relation.md)
- [Truth of a formula after universally quantifying a finite block of variables](universal-closure-preserves-truth-in-a-structure.md)
- [Validity and entailment of first-order sentences](validity-and-entailment-of-first-order-sentences.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Using their [reduction of monadic second-order consequence to role-fixing ALC instance checking](../../../modal-logic/description-logics/extended-description-logics/circumscription-and-roles/mso-consequence-to-role-fixing-instances.md) (§5, Theorem 22, p. 747), Bonatti, Lutz and Wolter conclude that instance checking in role-fixing $\mathcal{ALC}$ circumscribed knowledge bases is harder than any problem definable in second-order arithmetic and thus lies outside the analytical hierarchy (§5, p. 745), and note that the result extends from one binary relation symbol $r$ to any finite set $R$ of binary relation symbols (§5, p. 746).

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763: §5, pp. 745–747 (definitions of $\mathrm{MSO}(R)$ and $\mathrm{MSO}(r)$ and their consequence problem over unrestricted structures, first-order formulas as $\mathrm{MSO}(R)$ formulas, Theorems 20 and 22, and the p. 745 inference that role-fixing instance checking is harder than any problem definable in second-order arithmetic and lies outside the analytical hierarchy, which treats $\mathrm{MSO}(R)$ consequence as at least that hard, citing Thomason).
- J. Hostert, A. Dudenhefner and D. Kirst, [*Undecidability of Dyadic First-Order Logic in Coq*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2022.19), *ITP 2022*, LIPIcs 237, article 19, §4, Theorems 29 and 36, and §6.1, Theorem 58 (pp. 19:6–19:11, 19:16), corroborating undecidability of first-order validity with one binary relation in the $(\forall, \to)$ fragment.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): §7.1.1, pp. 316–317 (monadic second-order logic as an extension of first-order logic over arbitrary $\sigma$-structures).
- The Open Logic Project, [*The Open Logic Text*](https://builds.openlogicproject.org/open-logic-complete.pdf), complete build, release 17052d6 (2026-11-30): §§38.2–38.4, Definitions 38.2, 38.7, 38.11 and 38.12, pp. 603–607 (second-order formulas and satisfaction extending first-order logic over the same structures, with the same notions of validity and entailment).
