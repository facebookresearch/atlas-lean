# Strong progressivity of strongly adapted processes with continuous paths

Let $T$ be a preordered set with a second-countable metrizable topology and a $\sigma$-algebra $\mathcal T$ containing all open sets. On a measurable space $(\Omega,\mathcal A)$, let $(\mathcal F_t)_{t\in T}$ be an increasing family of sub-$\sigma$-algebras of $\mathcal A$.

Let $S$ be a pseudometrizable space. A map into $S$ is *strongly measurable* if it is the pointwise limit of a sequence of finite-valued maps with measurable fibers.

Suppose that $X_t:\Omega\to S$ is strongly measurable with respect to $\mathcal F_t$ for every $t\in T$ (strong adaptedness) and that $t\mapsto X_t(\omega)$ is continuous for every $\omega\in\Omega$. Then $X$ is *strongly progressive*: for every $t\in T$, writing $T_{\le t}=\{s\in T:s\le t\}$, the map

$$
T_{\le t}\times\Omega\longrightarrow S,\qquad (s,\omega)\longmapsto X_s(\omega)
$$

is strongly measurable for the product of the trace of $\mathcal T$ on $T_{\le t}$ and $\mathcal F_t$.

## Sources

- The mathlib Community, *Mathlib*, [`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Adapted.lean#L351 "MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous"); the definitions of strong adaptedness and strong progressivity are on lines 103–104 and 260–261 of the same file.
- The mathlib Community, *Mathlib*, [`MeasureTheory.StronglyMeasurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L65 "MeasureTheory.StronglyMeasurable") and [`MeasureTheory.SimpleFunc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/SimpleFunc.lean#L47 "MeasureTheory.SimpleFunc").
