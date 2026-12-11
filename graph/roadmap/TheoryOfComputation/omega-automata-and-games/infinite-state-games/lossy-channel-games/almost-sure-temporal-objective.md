# Almost-sure temporal objectives in lossy channel games

Let $S$ be the states of a concurrent stochastic lossy channel arena, written as words consisting of a location followed by the channel contents. A regular valuation is a set of such words recognized by a finite automaton. The temporal formulas considered here have regular valuations as atoms and are built using conjunction, disjunction, next ($\mathbf X$), eventually ($\mathbf F$) and always ($\mathbf G$).

An atom holds at a position of an infinite path when the state there belongs to the valuation. The next operator tests the next position; eventually and always test some, respectively every, position at or after the current one. Write $L(\varphi)$ for the measurable set of paths on which $\varphi$ holds at position zero. The almost-sure objective $\mathsf{AS}(\varphi)$ holds for a strategy profile $\sigma$ from state $s$ exactly when

$$
\mathbb P^\sigma_s\bigl(L(\varphi)\bigr)=1.
$$

## Depends on

- [Path measure of a strategy profile in a lossy channel arena](strategy-profile-path-measure.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Language of an LTL formula](../../../../Logic/temporal-logic/linear-temporal-logic/language.md)

## Proof depends on

None.

## Sources

- D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, [*Concurrent Stochastic Lossy Channel Games*](https://doi.org/10.4230/LIPIcs.CSL.2024.46), CSL 2024, §2, Definition 3 (LTL with regular valuations, without until), and §3.5, Definitions 9–10.
