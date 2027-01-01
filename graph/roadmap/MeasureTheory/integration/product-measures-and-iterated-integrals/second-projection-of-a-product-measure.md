# Second projection of a product measure

Let $X$ and $Y$ be measurable spaces. Let $\mu$ be a probability measure on $X$ and let $\nu$ be an s-finite measure on $Y$, that is, a countable sum of finite measures. Give $X\times Y$ the product σ-algebra.

The projection $p_2:X\times Y\to Y$ given by $p_2(x,y)=y$ is measurable and

$$
(p_2)_*(\mu\otimes\nu)=\nu.
$$

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`MeasureTheory.measurePreserving_snd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L227-L275), with [the measures and measurable spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L66-L69).
- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`SFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L32-L34) and [`MeasurePreserving`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L44-L47).
