# Satisfiability over products of ω with difference frames is Σ¹₁-complete

Deciding whether a bimodal formula is satisfiable in a product of the natural numbers $\langle\omega, <\rangle$ with a difference frame is $\Sigma^1_1$-complete.

**Theorem (Hampson and Kurucz).** $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiability, whether a given bimodal formula is true at some point of some model whose frame is the [product](../products-of-linear-orders-and-difference-frames.md) of $\langle\omega, <\rangle$ with a difference frame $\langle W, \neq\rangle$, is [$\Sigma^1_1$-complete](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in the analytical class $\Sigma^1_1$, and every decision problem in $\Sigma^1_1$ [many-one reduces](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to it.

The page assumes that the propositional variables are $P_0, P_1, \dots$, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. The decision problem is the predicate on $\mathbb N$ that holds at $m$ exactly when $m$ codes a formula that is $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiable.

## Remarks

The source's claims beyond the statement above. From Theorems 3.1 and 3.2 and Propositions 2.3 and 3.3, Hampson and Kurucz obtain their Corollary 3.4 on the one-variable first-order linear temporal logic FOLTL${}^{\neq}$: on finite linear orders its satisfiability problem is recursively enumerable yet undecidable, and on $\langle\omega, <\rangle$ it is $\Sigma^1_1$-complete, for constant as well as decreasing domains (p. 10). Neither source fixes the propositional variables or a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Satisfiability over products of ω with difference frames is in Σ¹₁](omega-times-difference-satisfiability-is-in-sigma-1-1.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md)
- [A counter machine has a computation visiting a state infinitely often exactly when its formula ψ is satisfiable over products of ω with difference frames](psi-satisfiable-iff-buchi-computation.md)
- [The Büchi problem is Σ¹₁-hard even for two counters and at most two transitions per state](buchi-hardness-for-labelled-counter-machines.md)
- [The Büchi formula is computable and has modal depth four](computable-buchi-formula.md)

## Expansion

The remaining proof prerequisite is transitivity of many-one reducibility, `ManyOneReducible.trans` in `Mathlib.Computability.Reduce`. Its page belongs under `## Proof depends on`.

## Sources

- C. Hampson and A. Kurucz, "Undecidable propositional bimodal logics and one-variable first-order linear temporal logics with counting", *ACM Transactions on Computational Logic* 16(3):1–36, 2015, doi:10.1145/2757285; read as arXiv:1407.1386v3, <https://arxiv.org/abs/1407.1386v3>, whose page numbers are used: Section 2.1, pp. 4–6, bimodal formulas, product frames, difference frames and $\mathcal C$-satisfiability; Section 3, p. 10, Theorem 3.1 and Corollary 3.4, and pp. 10–12, the proof of Theorem 3.1.
- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.1, p. 106, the Büchi problem for counter machines; Section 8.3.2, pp. 125–126, Theorem 8.14 and its proof, and p. 126, Corollary 8.16; Appendix A, pp. 217–218, many-one reductions, the class $\Sigma^1_1$ and hardness.
- R. Alur and T. A. Henzinger, "A really temporal logic", *Journal of the ACM* 41(1):181–204, 1994, doi:10.1145/174644.174651; read in a scanned copy of the journal version, whose page numbers are used, and in the authors' typeset copy: Lemma 8 and its proof, pp. 199–200.
