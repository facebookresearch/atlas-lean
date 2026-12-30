# Undecidability of the logic MS over metric spaces

Satisfiability of formulas of the logic MS of distance spaces in models based on metric spaces is undecidable, already for formulas whose only distance operators are the punctured discs $\exists^{< a}_{> 0}$, somewhere at a distance greater than $0$ and less than $a$, with natural numbers $a \geq 1$. Kutz, Wolter, Sturm, Suzuki and Zakharyaschev proved undecidability for four fragments of MS without nominals, over every class of distance spaces with the triangle inequality that contains the Euclidean plane, by a reduction of the tiling problem for $\mathbb{N} \times \mathbb{N}$ in which the centres of discs enforce the grid. Their article prints the reduction for the fragment $\mathcal{MS}_1[\mathbb{N}]$, whose operators are $\exists^{\le b}_{> 0}$, and treats the other fragments, that of the punctured discs among them, as analogous.

By contrast, over all distance spaces, and over the symmetric ones, MS satisfiability is decidable: MS translates into first-order logic with two variables, in which reflexivity and symmetry can be written down but the triangle inequality cannot. Restricted to the operators $\exists^{\le a}$ and $\exists^{> a}$, MS has the finite model property over metric spaces, and its satisfiability problem is EXPTIME-complete when the parameters are coded in unary.

- [Terms of the fragment MS₁ of MS with natural-number parameters](ms1-terms.md)
- [Formulas of the fragment MS₁ of MS with natural-number parameters](ms1-formulas.md)
- [The MS₁ tiling formula of a set of tile types](ms1-tiling-formula.md)
- [A tiling of ℕ × ℕ makes the tiling formula true in a model on the Euclidean plane](tilings-give-models-in-the-euclidean-plane.md)
- [A model of the tiling formula on a space with the triangle inequality gives a tiling of ℕ × ℕ](triangle-inequality-models-give-tilings.md)
- [MS₁ satisfiability is undecidable over every class of spaces with the triangle inequality that contains the Euclidean plane](ms1-satisfiability-is-undecidable.md)
- [Satisfiability over metric spaces of MS formulas with only punctured-disc operators is undecidable](punctured-disc-ms-undecidable-over-metric-spaces.md)
- [A grid from separated classes of points with near successors](grid-from-separated-classes-with-near-successors.md)
- [Colour classes of a scaled grid](colour-classes-of-a-scaled-grid.md)
- [A tiling formula with the punctured discs of radius 1 and 4 over metric spaces](punctured-disc-tiling-formula-over-metric-spaces.md)

## Sources

O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the [publisher's PDF as archived by the Internet Archive](https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true) on 2 June 2020, whose page numbers are used: Section 1, Table I, p. 264 (the decidability results), Section 2, pp. 265–271 (the languages FM and MS), Section 3, pp. 271–274 (the fragments $\mathcal{MS}_1$ to $\mathcal{MS}_4$, Theorem 3.1 and Lemmas 3.2 and 3.3), Section 4, pp. 274–287, and Section 5, pp. 287–292 (decidability of $\mathcal{MS}^{\sharp}$ and, in arbitrary and symmetric distance spaces, of the two-variable fragment).

R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, doi:10.1007/978-1-4020-5587-4_9; read in the [authors' copy](https://kuag19.github.io/homepage/st.pdf), whose own page numbers are used: Section 3.3, pp. 24–27, Theorem 1.9, the remark on distance spaces after it, and Theorem 1.10.
