# Gurevich–Shelah: inflationary and least fixed-point logics coincide

On finite structures, inflationary fixed-point logic, where stages accumulate under an arbitrary operator, defines exactly the same queries as least fixed-point logic restricted to positive operators.

**Theorem (Gurevich and Shelah, 1986).** Let $\mathrm{FO}(\mathrm{LFP})$ be first-order logic with least fixed points of operators defined by formulas positive in the fixed-point variable, and $\mathrm{FO}(\mathrm{IFP})$ first-order logic with inflationary fixed points $X^{\infty} = \bigcup_n X^n$, where $X^0 = \emptyset$ and $X^{n+1} = X^n \cup \varphi(X^n)$ for an arbitrary formula $\varphi$. Then on the class of all finite structures every $\mathrm{FO}(\mathrm{IFP})$-formula is equivalent to an $\mathrm{FO}(\mathrm{LFP})$-formula, so $\mathrm{FO}(\mathrm{IFP}) = \mathrm{FO}(\mathrm{LFP})$ on finite structures.

## Expansion

The key step is the stage comparison theorem: for an inflationary induction the relation "the tuple $\bar a$ enters no later than $\bar b$" is definable by a least fixed point of a positive formula. Using this definable stage comparison, the inflationary fixed point of an arbitrary formula can be expressed positively, since negative occurrences of the fixed-point variable refer only to earlier stages.

Key unstated prerequisites needed before this node is ready for formalization:

- Inflationary induction, its stages and the closure ordinal on finite structures
- Stage comparison relations and their definability by simultaneous positive inductions

## Depends on

- [Immerman-Vardi: FO + least fixed point is P on ordered structures](../immerman-vardi-theorem/immerman-vardi.md)

## Proof depends on

None.

## Sources

- Y. Gurevich and S. Shelah, "Fixed-point extensions of first-order logic", Annals of Pure and Applied Logic 32 (1986), 265–280, [doi:10.1016/0168-0072(86)90055-2](https://doi.org/10.1016/0168-0072%2886%2990055-2) (main theorem).
