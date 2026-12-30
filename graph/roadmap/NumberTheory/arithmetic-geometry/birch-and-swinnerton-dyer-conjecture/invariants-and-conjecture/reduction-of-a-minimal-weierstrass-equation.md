# Reduction of a minimal Weierstrass equation

Let $R$ be a discrete valuation ring with fraction field $K$ and normalized additive valuation
$v$, with $v(0)=+\infty$. Let

$$
W:\quad y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6
$$

be a [minimal Weierstrass equation](minimal-weierstrass-equation-over-a-dvr.md) over $R$.
Write $\Delta$ for its discriminant and $c_4=(a_1^2+4a_2)^2-24(2a_4+a_1a_3)$.
No assumption that $\Delta\ne 0$ is needed. At least one of the following holds:

- **Good reduction:** $v(\Delta)=0$.
- **Multiplicative reduction:** $v(\Delta)>0$ and $v(c_4)=0$.
- **Additive reduction:** $v(\Delta)>0$ and $v(c_4)>0$.

## Sources

- Mathlib, [`WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L321-L372), with multiplicative valuation $1$ for order zero and less than $1$ for positive order.
