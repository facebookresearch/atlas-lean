# MS₁ satisfiability is undecidable over every class of spaces with the triangle inequality that contains the Euclidean plane

Let $\mathcal{K}$ be a class of [distance spaces](../../distance-space.md) $(W, d)$ that satisfy the triangle inequality $d(x, z) \leq d(x, y) + d(y, z)$ for all $x, y, z \in W$, and suppose that $\mathcal{K}$ contains the Euclidean plane $(\mathbb{R}^2, d_2)$, with $d_2(x, y) = \sqrt{(x_1 - y_1)^2 + (x_2 - y_2)^2}$. Call a formula of the [fragment MS₁ with natural-number parameters](ms1-fragment.md), an $\mathcal{MS}_1[\mathbb{N}]$ formula, *satisfiable in* $\mathcal{K}$ when it is [true](../../holds-2-2.md) in some [model](../../model-2.md) whose distance space belongs to $\mathcal{K}$. Then satisfiability in $\mathcal{K}$ is undecidable: whether an $\mathcal{MS}_1[\mathbb{N}]$ formula is satisfiable in $\mathcal{K}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the $\mathcal{MS}_1[\mathbb{N}]$ formulas, over the variables $p_1, p_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes an $\mathcal{MS}_1[\mathbb{N}]$ formula and, if it does, the formula. The page assumes, as the page on [distance spaces](../../distance-space.md) does, that a distance space has a nonempty set of points, so that $\mathcal{K}$ is a class of nonempty spaces.

## Remarks

The source's Theorem 3.1 (p. 272) asserts, for every class $\mathcal{K} \subseteq \mathcal{D}_{tr}$ that contains $\langle \mathbb{R}^2, d_2 \rangle$, that satisfiability in models based on spaces of $\mathcal{K}$ is undecidable for every fragment $\mathcal{MS}_i[\mathbb{Q}^+/\mathbb{N}]$ with $1 \le i \le 4$; $\mathcal{D}_{tr}$ is the class of distance spaces that satisfy the triangle inequality (p. 266). Its proof is written out for $\mathcal{MS}_1[\mathbb{N}]$ only, the other fragments being declared analogous, and reduces the undecidable tiling problem for $\mathbb{N} \times \mathbb{N}$: for a set $T$ of tile types it builds a formula of $\mathcal{MS}_1[\mathbb{N}]$ that $\mathcal{K}$ satisfies if and only if $T$ tiles $\mathbb{N} \times \mathbb{N}$ (p. 272), namely the conjunction of $\neg(\chi_{0,0} \sqsubseteq \bot)$ with $\Gamma$, and proves this equivalence in two steps, Lemmas 3.2 and 3.3 (pp. 273–274). The page states the case $i = 1$ with parameters from $\mathbb{N}$, the case whose proof the source prints. The source defines neither a coding of formulas nor undecidability; the page adds the coding and the reading of undecidability above. The source does not say whether a distance space may be empty: its distance spaces $\langle W, d \rangle$ are only required to satisfy its axiom (1), $d(x, y) = 0$ if and only if $x = y$ (p. 261); the page adds that its spaces are nonempty.

## Depends on

- [The fragment MS₁ of MS with natural-number parameters](ms1-fragment.md)
- [Distance Space](../../distance-space.md)
- [Model](../../model-2.md)
- [Holds](../../holds-2-2.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The MS₁ tiling formula of a set of tile types](ms1-tiling-formula.md)
- [A tiling of ℕ × ℕ makes the tiling formula true in a model on the Euclidean plane](tilings-give-models-in-the-euclidean-plane.md)
- [A model of the tiling formula on a space with the triangle inequality gives a tiling of ℕ × ℕ](triangle-inequality-models-give-tilings.md)
- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 1, p. 261 (distance spaces), Section 2.1, p. 266 (the class $\mathcal{D}_{tr}$), and Section 3, Theorem 3.1 with its proof, pp. 272–274.
