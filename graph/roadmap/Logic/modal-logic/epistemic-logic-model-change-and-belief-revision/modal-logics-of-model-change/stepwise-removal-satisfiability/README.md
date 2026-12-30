# Satisfiability of stepwise removal logic

Satisfiability of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md) with two accessibility relations is undecidable, by a reduction from tiling the quadrant $\mathbb N \times \mathbb N$ with Wang tiles. Its valid formulas are nevertheless effectively axiomatizable, through a translation into first-order logic, and its model checking is PSPACE-complete.

- [Satisfiability of stepwise removal logic with two accessibility relations is undecidable](satisfiability-with-two-relations-undecidable.md)
- [The universal modality of stepwise removal logic](universal-modality.md)
- [The universal modality of stepwise removal logic holds where its argument holds at every point](universal-modality-holds-everywhere.md)
- [The stepwise removal tiling formula of a set of tile types](tiling-formula.md)
- [Computing stepwise removal tiling formulas from quadrant instances](tiling-formula-is-computable.md)
- [The functionality conjuncts force two successor functions with different values](functionality-conjuncts-force-functions.md)
- [The confluence conjunct makes two successor functions commute](confluence-conjunct-makes-functions-commute.md)
- [The stepwise removal tiling formula is satisfiable exactly when its tiles tile the quadrant](tiling-formula-satisfiable-iff-quadrant-tiling.md)

For a finite set of Wang tiles, the proof writes a formula with two diamonds $\Diamond_u$ and $\Diamond_r$ under the universal modality $\mathsf U\varphi = \varphi \wedge [-\neg\varphi]\bot$, which removal defines. The removal operator makes the grid rigid: the conjunct $\mathsf U\langle -\top\rangle(\Box_u\bot \wedge \Diamond_r\top)$ says that at every point the deletion of a single other point can remove all $R_u$-successors while keeping an $R_r$-successor, and with its mirror image it forces $R_u$ and $R_r$ to be functions whose values at a point differ. The conjunct $\mathsf U\langle -\top\rangle(\Diamond_r\Box_u\bot \wedge \Diamond_u\Box_r\bot)$ then makes the two functions commute, and the remaining conjuncts place exactly one tile at each point, with matching colors along both functions.

## Sources

J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), the version the authors marked as forthcoming in the journal, whose numbering and page numbers are used here, since the published version could not be opened: Section 2, p. 4 (Definition 2.1 and the definable notions); Section 3, p. 7 (effective axiomatizability); Theorem 5.1, p. 19 (model checking); and Section 5.2, Theorem 5.3, its proof and the remarks after it, pp. 23–24.
