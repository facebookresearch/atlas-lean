# Centered cubes shrink regularly

Fix $x\in\mathbb R^n$, $n\ge1$. For $r>0$, form the open cube $Q_r=\{y:|y_j-x_j|<r/\sqrt n\text{ for all }j\}$. This cube is contained in $B(x,r)$, and

$$
|B(x,r)|=\frac{|B(0,1)|\,n^{n/2}}{2^n}\,|Q_r|.
$$

Thus whenever $r_i>0$ tends to zero, the cubes $Q_{r_i}$ shrink regularly to $x$.

## Depends on

- [Regular shrinking to a point](regular-shrinking-to-a-point.md): use one bound for the ratio of enclosing-ball volume to set volume throughout the sequence.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the enclosing ball uses Euclidean distance.

## Proof depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md): summing the squared coordinate bounds gives $|y-x|^2<r^2$ inside the cube.
- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): the volume of the coordinate box is the product of its side lengths, $(2r/\sqrt n)^n$.
- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the open ball has volume $|B(0,1)|r^n$ by translation and dilation; comparison gives the stated ratio.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=53), Department of Mathematics, Aalto University, 2026, §2.3, Example 2.30(1), printed p. 50, including the explicit volume ratio for the open cube of side length $2r/\sqrt n$.
- At the pinned Mathlib revision the [volume of a product of open coordinate intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L245-L252) gives the box-volume factor. It is not a differentiation theorem.
