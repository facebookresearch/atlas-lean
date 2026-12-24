# The natural filtration as a pullback along the history map

Let $I$ be a preordered set and $\Omega$ a measurable space. For each $j\in I$, let $E_j$ be a metrizable space with its Borel σ-algebra and $X_j:\Omega\to E_j$ a [strongly measurable function](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md). For $i\in I$, define the history map

$$H_i:\Omega\longrightarrow\prod_{j\le i} E_j,\qquad H_i(\omega)=(X_j(\omega))_{j\le i}.$$

The [natural filtration](filtration-natural.md) at $i$ consists exactly of the preimages under $H_i$ of sets in the [product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md) $\mathcal P_i$:

$$\sigma(X_j:j\le i)=\{H_i^{-1}(B):B\in\mathcal P_i\}.$$

## Sources

- [Mathlib, `MeasureTheory.Filtration.natural_eq_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L427-L445).
