# A boundary gap for centered maximal averages of a ball indicator

Let $n\ge1$, $R>0$, and $f=\mathbf1_{B(0,R)}$ on Euclidean $\mathbb R^n$, with $B(x,r)$ the open ball and $|A|$ Lebesgue volume. Its centered Hardy–Littlewood maximal function is

$$
Mf(x)=\sup_{r>0}\frac{|B(x,r)\cap B(0,R)|}{|B(x,r)|}.
$$

At every $x\in B(0,R)$ one has $Mf(x)=1$. At every $x\in\partial B(0,R)$, **every radius** satisfies

$$
\frac{|B(x,r)\cap B(0,R)|}{|B(x,r)|}\le 1-2^{-n} \qquad (r>0).
$$

Consequently $Mf(x)\le 1-2^{-n}$ on the sphere and $Mf$ is discontinuous at each boundary point. This does not contradict lower semicontinuity: values approaching from inside are larger than the boundary value. The displayed upper bound is not asserted to be the exact boundary value.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Volume of the unit ball](../../../Analysis/partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md): Lebesgue volume of Euclidean balls.
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)

## Proof sketch

Every average of the indicator is at most one. For an interior center, a sufficiently small ball is contained in $B(0,R)$ and its average is one.

For a boundary center $x$ and any $r>0$, move a distance $r/2$ radially outward to $y=x+(r/2)x/R$. The open ball $B(y,r/2)$ lies inside $B(x,r)$ by the triangle inequality. It lies outside $B(0,R)$ because $|y|=R+r/2$ and each of its points has norm strictly larger than $R$. At least the fraction $|B(y,r/2)|/|B(x,r)|=2^{-n}$ of the averaging ball therefore has integrand zero. The bound survives taking the supremum over $r$. Centers approaching $x$ from the interior have maximal value one, so continuity fails there.

## Proof depends on

- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the indicator integral on an averaging ball is the volume of the intersection.
- [Monotonicity of a measure](../../measures/measures-and-countable-additivity/measures/measure-mono.md): the part of the averaging ball outside the input ball contains the outward subball.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translation and dilation give the exact volume fraction of the half-radius subball.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.1, Lemma 2.5 and Example 2.6, p. 36](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=39); [proof of the uniform boundary gap, p. 37](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=40).
