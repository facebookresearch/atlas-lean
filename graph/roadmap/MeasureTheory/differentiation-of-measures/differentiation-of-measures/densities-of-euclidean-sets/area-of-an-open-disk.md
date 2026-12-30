# Area of an open disk

For $x\in\mathbb R^2$ and $r\in\mathbb R$, let $B(x,r)=\{y\in\mathbb R^2:\|y-x\|_2<r\}$ be the [open ball](../../../../Topology/metric-spaces/metric-open-ball.md) in the Euclidean plane, empty for $r\le 0$. Its Lebesgue area is

$$
|B(x,r)|=\pi\max\{r,0\}^2.
$$

## Sources

- Mathlib, [`EuclideanSpace.volume_ball_fin_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L395-L397).
