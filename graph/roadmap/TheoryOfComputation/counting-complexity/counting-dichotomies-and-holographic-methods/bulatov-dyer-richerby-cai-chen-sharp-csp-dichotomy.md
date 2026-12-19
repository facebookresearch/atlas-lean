# Complexity dichotomy for counting constraint satisfaction problems ($\#\mathrm{CSP}$)

Every finite constraint language $\mathcal{F}$ of relations (or algebraic-complex weights) over a finite domain $D$ yields a counting problem $\#\mathrm{CSP}(\mathcal{F})$ that is either solvable in polynomial time or $\#\mathrm{P}$-hard, with no intermediate complexity.

## Statement

Let $D$ be a finite domain ($|D| \ge 2$) and let $\mathcal{F}$ be a finite set of functions $f : D^{r_f} \to \overline{\mathbb{Q}}$ taking algebraic complex values (in the unweighted case, relations $R \subseteq D^{r_R}$ taking values in $\{0, 1\}$). Define $\#\mathrm{CSP}(\mathcal{F})$ to be the problem of computing, given a set of variables $V$ and constraints $(f_j, t_j)$ with $f_j \in \mathcal{F}$ and $t_j \in V^{r_{f_j}}$, the partition function

$$
Z(I) = \sum_{\sigma : V \to D} \prod_j f_j(\sigma(t_j)).
$$

Then:

1. (Bulatov; Dyer–Richerby) For every finite unweighted relational language $\mathcal{F}$, $\#\mathrm{CSP}(\mathcal{F})$ is either in $\mathrm{FP}$ or $\#\mathrm{P}$-complete, and membership in the tractable class (strong balance) is decidable.
2. (Cai–Chen) For every finite set $\mathcal{F}$ of algebraic-complex-valued functions, $\#\mathrm{CSP}(\mathcal{F})$ is either in $\mathrm{FP}$ or $\#\mathrm{P}$-hard.

## Expansion


The unweighted proof starts with [the block structure of rectangular relations](rectangular-relations-complete-bipartite-blocks.md) and [the Mal'tsev characterization of strong rectangularity](maltsev-polymorphisms-characterize-strong-rectangularity.md). The [strong balance criterion](strong-balance-of-counting-constraint-languages.md) adds a rank condition on matrices that count completions in primitive-positive relations. The remaining steps are the Boolean affine dichotomy, the congruence-permutability formulation, the hardness and frame-based counting arguments for strong balance, its decidability proof, and the complex-weighted dichotomy proof.

## Depends on

- [Counting SAT is #P-complete](../counting-satisfiability-sat/count-sat-sharp-p-complete.md)
- [Strong balance of a counting constraint language](strong-balance-of-counting-constraint-languages.md)

## Proof depends on

- [Counting SAT is #P-complete](../counting-satisfiability-sat/count-sat-sharp-p-complete.md)
- [Rectangular relations have complete bipartite blocks](rectangular-relations-complete-bipartite-blocks.md)
- [Mal'tsev polymorphisms characterize strong rectangularity](maltsev-polymorphisms-characterize-strong-rectangularity.md)

## Background

- [Holant problems and planar matchgate signatures](holant-problems-and-matchgates.md): Holant problems generalize $\#\mathrm{CSP}$ to arbitrary vertex signatures.

## Sources

- A. A. Bulatov, "The complexity of the counting constraint satisfaction problem", *Journal of the ACM* 60(5):34:1–34:41, 2013, [https://doi.org/10.1145/2528400](https://doi.org/10.1145/2528400).
- M. Dyer and D. Richerby, "An effective dichotomy for the counting constraint satisfaction problem", *SIAM Journal on Computing* 42(3):1245–1274, 2013, Theorem 1, [https://doi.org/10.1137/100811258](https://doi.org/10.1137/100811258).
- J.-Y. Cai and X. Chen, "Complexity of counting CSP with complex weights", *Journal of the ACM* 64(3):19:1–19:39, 2017, Theorem 1.1, [https://doi.org/10.1145/2822891](https://doi.org/10.1145/2822891).
