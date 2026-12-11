# Ruess–Shankar soundness, termination and completeness of Shostak congruence closure

Integrating a canonizer and algebraic solver for a convex Shostak theory $T$ with ground congruence closure over uninterpreted functions yields a sound, terminating, and complete decision procedure for $\mathrm{EUF} \cup T$.

Let $T$ be a convex Shostak theory over signature $\Sigma_T$ with canonizer $\sigma$ and solver $\mathrm{solve}$ satisfying the Ruess–Shankar canonizer and solver axioms (including idempotence, subterm canonicity, and solved-form output), and let $\Sigma_U$ be a disjoint signature of uninterpreted function symbols. Consider the Ruess–Shankar transformation system (Ruess–Shankar 2001/2002, Chapter 3) acting on states containing a solved-form substitution $S$ (treating uninterpreted terms as abstracted variables), pending equalities, and disequalities, enforcing full recursive re-canonization of $S$ and congruence propagation whenever uninterpreted terms $f(a_1, \dots, a_m)$ and $f(b_1, \dots, b_m)$ share canonical representatives across all arguments.

**Theorem (Ruess–Shankar; Ganzinger).** For every convex Shostak theory $T$ satisfying the Ruess–Shankar canonizer and solver requirements:

1. *Termination:* The Ruess–Shankar inference system terminates on every finite conjunction of ground $(\Sigma_U \cup \Sigma_T)$-equalities and disequalities.
2. *Soundness and completeness:* The procedure derives a contradiction ($\bot$) if and only if the input conjunction is unsatisfiable in $\mathrm{EUF} \cup T$.

This addresses the nontermination and incompleteness counterexamples to Shostak's original 1984 algorithm (Ruess–Shankar 2002, Chapter 1).

## Depends on

- [Shostak theories: canonizers and algebraic solvers](shostak-canonizer-and-algebraic-solver.md)
- [Congruence closure by union-find](../../satisfiability-modulo-theories/congruence-closure-by-union-find.md)
- [Congruence closure on a term set](../../../../Logic/proof-theory/congruence-closure/cong-closure-on.md)

## Proof depends on

- [Shostak theories: canonizers and algebraic solvers](shostak-canonizer-and-algebraic-solver.md)
- [Congruence closure decides conjunctions of ground equalities](../../satisfiability-modulo-theories/congruence-closure-decides-conjunctions-of.md)

## Sources

- H. Ruess and N. Shankar, "Deconstructing Shostak", in *LICS 2001*, IEEE, 2001, pp. 19–28, [doi:10.1109/LICS.2001.932479](https://doi.org/10.1109/LICS.2001.932479), expanded CSL Technical Report (2002) [https://www.csl.sri.com/people/shankar/shostakTR.pdf](https://www.csl.sri.com/people/shankar/shostakTR.pdf) (Chapters 1, 3, and 4: counterexamples to Shostak 1984, corrected algorithm, and proofs of termination, soundness, and completeness).
- H. Ganzinger, "Shostak light", in *CADE-18*, LNAI 2392, Springer, 2002, pp. 332–346, [doi:10.1007/3-540-45620-1_28](https://doi.org/10.1007/3-540-45620-1_28) (Section 1 and Theorem 2: abstract inference-system reconstruction and convexity requirement for Shostak's method).
