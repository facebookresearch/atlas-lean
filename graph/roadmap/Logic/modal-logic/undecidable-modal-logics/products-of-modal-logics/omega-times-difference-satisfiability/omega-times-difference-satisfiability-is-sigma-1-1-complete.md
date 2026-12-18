# Satisfiability over products of ω with difference frames is Σ¹₁-complete

Deciding whether a bimodal formula is satisfiable in a product of the natural numbers $\langle\omega, <\rangle$ with a difference frame is $\Sigma^1_1$-complete.

**Theorem (Hampson and Kurucz).** $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiability, whether a given bimodal formula is true at some point of some model whose frame is the [product](../products-of-linear-orders-and-difference-frames.md) of $\langle\omega, <\rangle$ with a difference frame $\langle W, \neq\rangle$, is [$\Sigma^1_1$-complete](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md): it is in the analytical class $\Sigma^1_1$, and every decision problem in $\Sigma^1_1$ [many-one reduces](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to it.

The page assumes that the propositional variables are $P_0, P_1, \dots$, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. The decision problem is the predicate on $\mathbb N$ that holds at $m$ exactly when $m$ codes a formula that is $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiable.

## Remarks

The source's claims beyond the statement above. From Theorems 3.1 and 3.2 and Propositions 2.3 and 3.3, Hampson and Kurucz obtain their Corollary 3.4 on the one-variable first-order linear temporal logic FOLTL${}^{\neq}$: on finite linear orders its satisfiability problem is recursively enumerable yet undecidable, and on $\langle\omega, <\rangle$ it is $\Sigma^1_1$-complete, for constant as well as decreasing domains (p. 10). Neither source fixes the propositional variables or a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Satisfiability over products of ω with difference frames is in Σ¹₁](omega-times-difference-satisfiability-is-in-sigma-1-1.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md)
- [A counter machine has a computation visiting a state infinitely often exactly when its formula ψ is satisfiable over products of ω with difference frames](psi-satisfiable-iff-buchi-computation.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/recurring-computations-of-two-counter-machines.md)

## Expansion

The upper bound is the page on membership in $\Sigma^1_1$, itself a node still to expand. For the lower bound, Hampson's thesis maps a counter machine $\mathcal M$ and a state $\ell$ to the formula $\psi_{\mathcal M, \ell}$, which is satisfiable over these products exactly when $\mathcal M$ has a computation in which $\ell$ occurs infinitely often, and cites Alur and Henzinger for the $\Sigma^1_1$-hardness of that Büchi problem; composing many-one reductions then gives the theorem. This page becomes ready once pages state three steps, all to go under `## Proof depends on`: that the counter machines defined in this folder have a $\Sigma^1_1$-hard [Büchi problem](buchi-problem-for-counter-machines.md), from a settled source; that the map $(\mathcal M, \ell) \mapsto \psi_{\mathcal M, \ell}$ is computable, which the thesis takes for granted in the proof of its Theorem 8.14 (p. 125); and that many-one reductions compose, which Mathlib proves as `ManyOneReducible.trans`. Alur and Henzinger prove the hardness for nondeterministic two-counter machines, as the page [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/recurring-computations-of-two-counter-machines.md) states for the same machines; a translation of those machines into counter machines given by labelled transitions, preserving computations that visit a designated instruction infinitely often, would carry it over.

Hampson and Kurucz prove the lower bound with a reduction of their recurrence problem for counter machines through their Claim 3.5 and Lemma 3.7 (pp. 10–12); the pages follow the thesis instead.

## Sources

- C. Hampson and A. Kurucz, "Undecidable propositional bimodal logics and one-variable first-order linear temporal logics with counting", *ACM Transactions on Computational Logic* 16(3):1–36, 2015, doi:10.1145/2757285; read as arXiv:1407.1386v3, <https://arxiv.org/abs/1407.1386v3>, whose page numbers are used: Section 2.1, pp. 4–6, bimodal formulas, product frames, difference frames and $\mathcal C$-satisfiability; Section 3, p. 10, Theorem 3.1 and Corollary 3.4, and pp. 10–12, the proof of Theorem 3.1.
- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.1, p. 106, the Büchi problem for counter machines; Section 8.3.2, pp. 125–126, Theorem 8.14 and its proof, and p. 126, Corollary 8.16; Appendix A, pp. 217–218, many-one reductions, the class $\Sigma^1_1$ and hardness.
- R. Alur and T. A. Henzinger, "A really temporal logic", *Journal of the ACM* 41(1):181–204, 1994, doi:10.1145/174644.174651; read in a scanned copy of the journal version, whose page numbers are used, and in the authors' typeset copy: Lemma 8 and its proof, pp. 199–200.
