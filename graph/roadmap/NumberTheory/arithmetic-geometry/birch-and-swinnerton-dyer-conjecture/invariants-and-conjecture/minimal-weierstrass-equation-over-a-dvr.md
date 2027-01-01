# Existence of a minimal Weierstrass equation over a discrete valuation ring

Let $R$ be a discrete valuation ring with fraction field $K$ and normalized additive valuation
$v$, with $v(0)=+\infty$. Let $W$ be any Weierstrass equation over $K$:

$$
y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6.
$$

There exist $u\in K^\times$ and $r,s,t\in K$ such that the change of variables

$$
x=u^2x'+r,\qquad y=u^3y'+u^2sx'+t
$$

gives a **minimal** equation $W'$: its coefficients belong to $R$, and $v(\Delta_{W'})$ is
least among the discriminant orders of all integral equations obtained from $W$ by changes
of this form. Here $\Delta$ denotes the Weierstrass discriminant; it need not be nonzero.

## Sources

- Mathlib, [`WeierstrassCurve.exists_isMinimal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L271-L297), with minimality expressed by maximizing the multiplicative valuation.
