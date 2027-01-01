# Buckley–Leverett rarefaction and shock

Let $f:[0,1]\to[0,1]$ be smooth and nondecreasing, with $f(0)=0$, $f(1)=1$ and $f'(1)<1$ (left derivative). For some $s_i\in(0,1)$ let $f$ be strictly convex on $[0,s_i]$ and strictly concave on $[s_i,1]$. Write $s^*\in(s_i,1)$ for the [tangency point](buckley-leverett-tangency-point.md) and $\sigma=f'(s^*)=f(s^*)/s^*$ for the shock speed. For the entropy formulation, extend $f$ outside $[0,1]$ by its endpoint tangent lines.

Consider the Riemann problem for injection on the real line:

$$
s_t+f(s)_x=0,\qquad s(x,0)=\begin{cases}1 & x<0,\\0 & x>0.\end{cases}
$$

For every $T>0$ the unique Kružkov entropy solution on $\mathbb R\times(0,T)$ is given almost everywhere by $s(x,t)=U(x/t)$, where

$$
U(\xi)=\begin{cases}
1 & \xi\le f'(1),\\
(f'|_{[s^*,1]})^{-1}(\xi) & f'(1)<\xi<\sigma,\\
0 & \xi\ge\sigma.
\end{cases}
$$

The rarefaction ends at the shock $x=\sigma t$ with left trace $s^*$ and right trace $0$. The Rankine–Hugoniot relation and the Oleinik entropy condition for this jump read

$$
\sigma(s^*-0)=f(s^*)-f(0),\qquad f(r)\le \sigma r\quad(0<r<s^*).
$$

## Depends on

- [Tangency point for a Buckley–Leverett flux](buckley-leverett-tangency-point.md)
- [Kružkov entropy solution](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)
- [Rankine–Hugoniot jump relation](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/rankine-hugoniot-jump-condition.md)
- [Lax entropy condition for scalar conservation laws](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/lax-entropy-condition-for-scalar-shocks.md): only the oriented Oleinik E-condition for nonconvex fluxes.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Weak residual of a moving step](../scalar-shocks-jump-relations-for-one-dimensional/weak-residual-moving-step.md)
- [Kružkov contraction and uniqueness](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)

## Sources

- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press, 2002, for the Buckley-Leverett equation and nonconvex Riemann problems.
