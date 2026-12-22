# General solution of the fourth-order spatial equation

Let $\omega>0$ be real. Every real-valued function $X$ on the open interval $(0,1)$ that is four times [differentiable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) and satisfies

$$X^{(4)}(x)=\omega^4X(x)\quad\text{for all }x\in(0,1)$$

is of the form

$$X(x)=Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)\quad\text{for all }x\in(0,1)$$

for some real constants $A$, $B$, $C$ and $D$. The identically zero function is included, with $A=B=C=D=0$.

## Depends on

- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Value and second derivative of the fourth-order spatial profile at the origin](fourth-order-spatial-profile-even-initial-data.md)

## Related results

- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Expansion

The [origin evaluation lemma](fourth-order-spatial-profile-even-initial-data.md) gives the value and second derivative of the proposed profile. The remaining steps are to compute its first and third derivatives at the coordinate origin, match all four initial values after centering the profile at a point of $(0,1)$, and apply uniqueness on that interval.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12, §5.2, p. 283.
