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

## Related results

- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Expansion

Prove that, for real $\omega>0$, every four times differentiable function $X$ on $(0,1)$ with $X^{(4)}=\omega^4X$ there satisfies $X(x)=Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)$ on $(0,1)$ for some real constants $A$, $B$, $C$ and $D$ (Lebl, §5.2, p. 283, which states the general solution without proof).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, p. 283.
