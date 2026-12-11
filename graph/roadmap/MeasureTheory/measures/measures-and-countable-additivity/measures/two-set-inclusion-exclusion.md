# Measure of a union with finite overlap

If $D$ and $E$ are measurable subsets of a measure space $(X,\mathcal S,\mu)$ and $\mu(D\cap E)<\infty$, then $\mu(D\cup E)=\mu(D)+\mu(E)-\mu(D\cap E)$.

## Depends on

- [Measure](measure.md)

## Proof depends on

- [Finite additivity of a measure](measure-bi-union-finset.md)
- [Removing a subset of finite measure](finite-measure-difference.md)

## Sources

- Mathlib: the [additive union–intersection identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Basic.lean#L100-L104) and [cancellation of a finite extended nonnegative summand](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/ENNReal/Operations.lean#L349-L350).
- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
