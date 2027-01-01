# Mass distribution principle for a diameter bound

Let $X$ be an extended metric space with its Borel σ-algebra, $\mu$ a measure on $X$, $s\in\mathbb R$
and $0<\delta\le\infty$. Suppose that for **every** subset $A\subseteq X$ with
$\operatorname{diam} A\le\delta$ we have

$$
\mu(A)\le (\operatorname{diam} A)^s.
$$

Then $\mu\le\mathcal H^s$, where $\mathcal H^s$ is [Hausdorff measure](d-dimensional-hausdorff-measure/hausdorff-measure.md).
The inequality compares the measures on all subsets, using outer measure even on nonmeasurable sets.
The empty set has diameter zero. Powers in $[0,\infty]$ take $0^0=\infty^0=1$;
for $s>0$ the powers of $0$ and $\infty$ are $0$ and $\infty$, respectively, and for $s<0$ they are $\infty$ and $0$.

## Sources

- Mathlib, [order on measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/CompleteLattice.lean#L36-L49) and [diameter of the empty set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Diam.lean#L64).
- Mathlib, [`MeasureTheory.Measure.le_hausdorffMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L541-L544) and [powers of extended nonnegative reals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean#L497-L527).
