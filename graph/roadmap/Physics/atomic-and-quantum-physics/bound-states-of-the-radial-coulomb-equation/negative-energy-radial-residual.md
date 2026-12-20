# Radial Coulomb residual under the negative-energy substitution

Let $\gamma>0$ and $\lambda<0$ be real, and let $\ell$ be a nonnegative integer. Let $\tau_\ell$ be the differential expression of the reduced radial Coulomb operator, so $(\tau_\ell u)(r)=-u''(r)+(\ell(\ell+1)/r^2-\gamma/r)u(r)$. Put $a=2\sqrt{-\lambda}$. For any twice differentiable function $v:(0,\infty)\to\mathbb C$, define $u(r)=(ar)^{\ell+1}e^{-ar/2}v(ar)$ for $r>0$. Then at every $r>0$, with $x=ar$,

$$
(\tau_\ell u)(r)-\lambda u(r)
=-a^2 x^\ell e^{-x/2}\left[xv''(x)+(2\ell+2-x)v'(x)+\left(\frac{\gamma}{a}-(\ell+1)\right)v(x)\right].
$$

The derivatives of $u$ are taken with respect to $r$, and those of $v$ with respect to $x$.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), ISBN 978-1-4704-1704-8, §10.4, p. 268, proof of Theorem 10.10, change of variables immediately before (10.67).
