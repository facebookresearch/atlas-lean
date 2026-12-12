# Grohe's theorem: fixed-point logic with counting captures PTIME on minor-closed graph classes

While fixed-point logic with counting fails to capture polynomial time on all finite graphs, it captures every polynomial-time isomorphism-invariant graph property on every proper minor-closed class of graphs.

**Theorem (Grohe, 2010/2012/2017).** Let $\mathcal{C}$ be any proper minor-closed class of finite graphs (that is, $\mathcal{C}$ excludes at least one finite graph $H$ as a minor). Then inflationary fixed-point logic with counting, $\mathsf{IFP} + \mathsf{C}$, captures $\mathsf{PTIME}$ on $\mathcal{C}$: an isomorphism-invariant class of graphs $\mathcal{P} \subseteq \mathcal{C}$ is decidable in polynomial time if and only if there exists an $(\mathsf{IFP} + \mathsf{C})$-sentence $\varphi$ such that for all $G \in \mathcal{C}$, $G \models \varphi \iff G \in \mathcal{P}$.

In fact, Grohe proves that every proper minor-closed class $\mathcal{C}$ admits $\mathsf{IFP} + \mathsf{C}$-definable canonization; consequently, $\mathsf{IFP} + \mathsf{C}$ captures $\mathsf{PTIME}$ on $\mathcal{C}$ and $k$-dimensional Weisfeiler–Leman identifies all graphs in $\mathcal{C}$ for some constant $k = k(\mathcal{C})$.

## Depends on

- [Immerman-Vardi: FO + least fixed point is P on ordered structures](immerman-vardi.md)
- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Immerman-Vardi: FO + least fixed point is P on ordered structures](immerman-vardi.md)
- [Weisfeiler–Leman equivalence](../../complexity-classes/weisfeiler-leman-complexity/equivalent.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Expansion

Formalize $\mathsf{IFP} + \mathsf{C}$ (first-order logic with inflationary fixed-point operators and two-sorted counting quantifiers over finite structures) and $\mathsf{IFP} + \mathsf{C}$-definable canonization. Build the structural induction following Grohe's monograph: (1) definable canonization on bounded-treewidth graphs and graphs embeddable on a fixed surface; (2) definable treelike decompositions of graphs excluding a fixed minor $H$ via the Robertson–Seymour graph structure theorem; and (3) lifting canonization across adhesions and vortices via definable color refinement to reduce any $\mathsf{PTIME}$ property on $\mathcal{C}$ to Immerman–Vardi on canonized ordered copies.

## Sources

- M. Grohe, "Fixed-point definability and polynomial time on graphs with excluded minors", *Journal of the ACM* 59(5) (2012), Article 27 (conference version: *LICS 2010*, 179–188).
- M. Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure Theory*, Lecture Notes in Logic 47, Cambridge University Press, 2017.
