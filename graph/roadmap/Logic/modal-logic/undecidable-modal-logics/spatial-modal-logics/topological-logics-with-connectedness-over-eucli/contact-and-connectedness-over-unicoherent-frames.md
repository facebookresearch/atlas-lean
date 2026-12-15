# Satisfiability of Cc over a class of unicoherent, finitely decomposable frames with a member on some ℝⁿ, n ≥ 2, containing all polyhedra is r.e.-hard

Let $\mathcal{K}$ be a class of [frames](regular-closed-sets-and-frames.md), each of them [unicoherent and finitely decomposable](unicoherent-and-finitely-decomposable-frames.md), such that $\mathcal{K}$ contains some frame $(\mathbb{R}^n, \mathcal{S})$ with $n \geq 2$ and $\mathrm{RCP}(\mathbb{R}^n) \subseteq \mathcal{S}$, where $\mathrm{RCP}(\mathbb{R}^n)$ is the Boolean algebra of [polyhedra](polyhedra.md) of $\mathbb{R}^n$. Then, with $\mathit{Sat}$ as on the page on [the languages and their satisfiability](languages-and-satisfiability.md), $\mathit{Sat}(\mathcal{C}c, \mathcal{K})$ is r.e.-hard.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. A set $X$ of formulas is *r.e.-hard* when every [recursively enumerable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) set of natural numbers is [many-one reducible](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the set of codes of members of $X$.

## Remarks

The source states: "**Theorem 4.1.** *Let $\mathcal{K}$ be any class of unicoherent, finitely decomposible frames, such that $\mathcal{K}$ contains some frame of the form $(\mathbb{R}^n, \mathcal{S})$, $n \geq 2$, where $\mathsf{RCP}(\mathbb{R}^n) \subseteq \mathcal{S}$. Then the problem $\mathit{Sat}(\mathcal{C}c, \mathcal{K})$ is r.e.-hard.*" (p. A:14), and its proof begins: "We proceed via a reduction of the Post correspondence problem (PCP), constructing, for any instance $\mathsf{W}$, a formula $\varphi_{\mathsf{W}}$ with the property that (*i*) if $\mathsf{W}$ is positive then $\varphi_{\mathsf{W}}$ is satisfiable over $\mathsf{RCP}(\mathbb{R}^n)$, $n \geq 2$, and (*ii*) if $\varphi_{\mathsf{W}}$ is satisfiable over a unicoherent, finitely decomposible frame then $\mathsf{W}$ is positive." (p. A:14); on the Post correspondence problem it states "Fix finite alphabets $\mathsf{T}$ and $\mathsf{U}$, where $|\mathsf{T}| \geq 7$ and $|\mathsf{U}| \geq 2$." and "The set of positive PCP instances is known to be r.e.-complete [Post 1946], and remains so even under the restriction that $\mathsf{w}^k(t)$ is non-empty for every $t \in \mathsf{T}$." (p. A:10). The source defines neither a coding of formulas nor r.e.-hardness; the page adds the coding and the reading of r.e.-hardness above.

## Depends on

- [Regular closed sets and frames](regular-closed-sets-and-frames.md)
- [Polyhedra in ℝⁿ](polyhedra.md)
- [Topological logics with connectedness predicates and their satisfiability](languages-and-satisfiability.md)
- [Unicoherent and finitely decomposable frames](unicoherent-and-finitely-decomposable-frames.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, "Topological logics with connectedness over Euclidean spaces", *ACM Transactions on Computational Logic* 14(2), article 13, pp. 13:1–13:48, 2013, [doi:10.1145/2480759.2480765](https://doi.org/10.1145/2480759.2480765); read in the [authors' copy](https://titan.dcs.bbk.ac.uk/~roman/papers/acm-8.4.pdf) of the final version, typeset on 1 June 2013 with pages numbered A:1 to A:46, whose page, section and theorem numbers are used here: Section 2.5, p. A:10 (the Post correspondence problem), and Section 4, Theorem 4.1 and its proof, pp. A:14–A:19, with Lemmas 2.1 to 2.4, pp. A:7–A:10.
