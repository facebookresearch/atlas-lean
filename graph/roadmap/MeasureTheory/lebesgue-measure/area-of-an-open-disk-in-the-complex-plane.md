# Area of an open disk in the complex plane

For $a\in\mathbb C$ and $r\in\mathbb R$, let $B(a,r)=\{z\in\mathbb C:|z-a|<r\}$. Its planar Lebesgue measure is

$$
|B(a,r)|=\pi\,\max\{r,0\}^2.
$$

This includes the empty disk for $r\le 0$.

## Sources

- Mathlib, [`Complex.volume_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L421 "Complex.volume_ball").
