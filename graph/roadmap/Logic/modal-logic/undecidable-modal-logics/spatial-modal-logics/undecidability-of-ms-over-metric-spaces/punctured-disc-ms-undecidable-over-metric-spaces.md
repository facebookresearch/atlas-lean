# Satisfiability over metric spaces of MS formulas with only punctured-disc operators is undecidable

Let the [terms](../../term-2.md) and [formulas](../../formula-4.md) of the logic MS of distance spaces be built over the variables $p_1, p_2, \dots$ and the nominals $\ell_1, \ell_2, \dots$: the terms from the variables and the singletons $\{\ell_i\}$ by complement $\neg$, intersection $\sqcap$ and the [distance tests](../../distance-test.md) $\exists^{= a}$, $\exists^{< a}$, $\exists^{> a}$ and $\exists^{< b}_{> a}$ for nonnegative rational numbers $a$ and $b$, with $a < b$ in the last, and the formulas from atoms $s \sqsubseteq t$, for terms $s$ and $t$, by negation $\neg$ and conjunction $\wedge$. In a [model](../../model-2.md) on a [distance space](../../distance-space.md) $(W, d)$, the [denotation](../../denote.md) of $\exists^{< b}_{> a} s$ is the set of points $x \in W$ for which some point $y$ in the denotation of $s$ has $a < d(x, y) < b$; the operator $\exists^{< a}_{> 0}$ thus looks for a witness at a distance greater than $0$ and less than $a$, in the punctured open ball of radius $a$ around the point. Then no multi-stack machine decides, for an MS formula in which every distance operator is $\exists^{< a}_{> 0}$ for some natural number $a \geq 1$, whether the formula is [satisfiable over metric spaces](../../metric-satisfiable.md), that is, true in some model whose distance space is [metric](../../is-metric.md): the set of those formulas that are true in some model on a metric space is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that these formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes such a formula and, if it does, the formula.

## Remarks

The survey states the result above as Theorem 1.9 of its Section 3.3 (p. 27 of the copy read) and explains that the proof forces the grid $\mathbb{N} \times \mathbb{N}$ with the centres of the punctured discs that these operators provide. Its MS has terms built with the operators $\exists^{= a}$, $\exists^{< a}$, $\exists^{> a}$ and $\exists^{< b}_{> a}$ for $a < b$ in $\mathbb{Q}_{\geq 0}$ and with nominals, which denote single points, and formulas that are Boolean combinations of atoms $\tau_1 \sqsubseteq \tau_2$ (pp. 25–26); its metric spaces have nonempty sets of points (Section 3.1, p. 11).

The original article's Theorem 3.1 (p. 272) asserts undecidability of satisfiability for every fragment $\mathcal{MS}_i[\mathbb{Q}^+/\mathbb{N}]$ with $1 \le i \le 4$, in models based on spaces of any class $\mathcal{K} \subseteq \mathcal{D}_{tr}$ that contains $\langle \mathbb{R}^2, d_2 \rangle$. There $\mathcal{MS}_2[\mathbb{Q}^+/\mathbb{N}]$ is $\mathcal{MS}_1[\mathbb{Q}^+/\mathbb{N}]$ with $E^{>0}_{< b}$ in place of $E^{>0}_{\le b}$ (p. 271), $\mathcal{M}$ is the class of metric spaces and $\mathcal{D}_{tr}$ that of distance spaces with the triangle inequality (p. 266), and the Euclidean spaces $\langle \mathbb{R}^n, d_n \rangle$ are named as perhaps the most familiar metric spaces (p. 261). The proof is written out for $\mathcal{MS}_1[\mathbb{N}]$ only, the other fragments being declared analogous (p. 272). The article's $\mathcal{MS}_2[\mathbb{N}]$ has no nominals; the page keeps the survey's form, which admits them. Neither source defines a coding of formulas or undecidability by a machine model; the page adds the coding and the reading of undecidability above.

## Depends on

- [Term](../../term-2.md)
- [Formula](../../formula-4.md)
- [Distance Test](../../distance-test.md)
- [Model](../../model-2.md)
- [Distance Space](../../distance-space.md)
- [Denote](../../denote.md)
- [Metric Satisfiable](../../metric-satisfiable.md)
- [Is Metric](../../is-metric.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A tiling formula with the punctured discs of radius 1 and 4 over metric spaces](punctured-disc-tiling-formula-over-metric-spaces.md)
- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, doi:10.1007/978-1-4020-5587-4_9; read in the authors' copy, <https://kuag19.github.io/homepage/st.pdf>, whose own page numbers are used: Section 3.1, p. 11 (metric spaces), and Section 3.3, pp. 25–27 (the logic MS and Theorem 1.9).
- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 1, p. 261 (the Euclidean spaces), Section 2.1, p. 266 (the classes $\mathcal{M}$ and $\mathcal{D}_{tr}$), and Section 3, p. 271 (the fragments $\mathcal{MS}_i$) and Theorem 3.1, p. 272.
