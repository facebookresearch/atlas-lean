# General solution of the fourth-order spatial equation

Let $\omega>0$ be real. Every real-valued function $X$ on the open interval $(0,1)$ that is four times differentiable and satisfies

$$X^{(4)}(x)=\omega^4X(x)\quad\text{for all }x\in(0,1)$$

is of the form

$$X(x)=Ae^{\omega x}+Be^{-\omega x}+C\sin(\omega x)+D\cos(\omega x)\quad\text{for all }x\in(0,1)$$

for some real constants $A$, $B$, $C$ and $D$. The identically zero function is included, with $A=B=C=D=0$.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): a solution is determined by its value and first three derivatives at one point.

## Related results

- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md): the same span written with hyperbolic functions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, pp. 282–283, the general solution to $X^{(4)}-\omega^4X=0$ displayed on p. 283.

Prove that $e^{\omega x}$, $e^{-\omega x}$, $\sin(\omega x)$ and $\cos(\omega x)$ each solve $X^{(4)}=\omega^4X$, that a solution is determined by its value and first three derivatives at one point, and that these four functions can match any such data.
