# Satisfiability with one transitive rigid role is undecidable

Fix either $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF},\mathsf{AG}}$ or its strict variant $\mathrm{CTL}_{\mathcal{ALC}}^{\mathsf{EF}^{<},\mathsf{AG}^{<}}$. Given a concept $C$ of this fragment mentioning at most one rigid role $r$ and no other role, it is undecidable whether $C$ is satisfiable at the root of a [temporal interpretation](ctl-dl-interpretation.md) in which $r^{\mathcal I_w}$ is transitive at every time node $w$. The TBox is empty.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability with unbounded cluster-depth in product frames](../../undecidable-modal-logics/products-of-modal-logics/unbounded-cluster-depth-product-frames.md)
- [EF means reachability](../../../temporal-logic/computation-tree-logic/exists-finally-iff-reachable.md)
- [AG means universal reachability](../../../temporal-logic/computation-tree-logic/forall-globally-iff-reachable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Gutiérrez-Basulto, Jung and Schneider present the non-strict case as a rephrasing of satisfiability in the transitive product $\mathbf{S4}\times\mathbf{K4}$. In the modal reading, the first coordinate follows temporal reachability and the second follows the rigid role. The strict operators instead quantify over proper descendants. A further expansion should supply the truth-preserving translations between pointed product models and temporal interpretations, including the tree unravelling for serial time and the choice of reflexive or strict reachability for the two fragments. Appendix A illustrates that distinction in its transfer from product models to temporal interpretations for Theorem 2.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF p. 3 (§3, Theorem 1: the two fragments, role budget and transitivity; §2: root satisfiability), and pp. 11–13 (Appendix A, Theorem 14 and the modal-to-temporal transfer in the proof of Theorem 2).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics,” *Journal of Symbolic Logic* 70(3):993–1021, 2005, [author copy](https://kuag19.github.io/homepage/prod.pdf), p. 5 (§3, Theorem 1, including the cluster-depth condition and the undecidability of products of two such transitive frame classes), and pp. 22–23 (§5.4, transfer to the satisfiability problem).
