# The equation of $X_0(24)$ has the least discriminant among its changes of variables

Let $W$ be the Weierstrass equation $y^2 = x^3 - x^2 - 4x + 4$ over $\mathbb{Z}$, with coefficients
$(a_1, a_2, a_3, a_4, a_6) = (0, -1, 0, -4, 4)$ and discriminant $\Delta_W$. A change of variables over $\mathbb{Q}$ is a
substitution

$$x = u^2 x' + r, \qquad y = u^3 y' + s u^2 x' + t, \qquad u \in \mathbb{Q}^\times, \ r, s, t \in \mathbb{Q},$$

which turns $W$ into a Weierstrass equation $W'$ over $\mathbb{Q}$.

Then for every change of variables over $\mathbb{Q}$ whose resulting equation $W'$ has all its coefficients in $\mathbb{Z}$,

$$|\Delta_W| \le |\Delta_{W'}|.$$

That is, $W$ has the least absolute value of the discriminant among the integral equations obtained from it by a change of
variables over $\mathbb{Q}$: it is a global minimal equation over $\mathbb{Z}$.

## Depends on

This node has no prerequisites.

## Proof depends on

- [The discriminant of the equation of $X_0(24)$](discriminant-of-the-equation-of-x0-24.md), for $\Delta_W = 2^8 \cdot 3^2$, which no prime twelfth power divides

The rest of its proof is that of the sources below: a change of variables multiplies the discriminant by $u^{-12}$,
$u^{12} \Delta_{W'} = \Delta_W$ (Milne, Theorem 2.4(b), p. 52). Writing $u^{-1} = n/d$ in lowest terms, $d^{12}$ divides
$\Delta_W$ when $W'$ is integral, so $d = 1$ and $|\Delta_{W'}| = |n|^{12} |\Delta_W| \ge |\Delta_W|$. Ligozat lists the
equation as minimal (table (4.2.6), p. 45).

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version, <https://jmilne.org/math/Books/EC2.pdf>, cited by the page
  numbers printed in that version: Chapter II, Theorem 2.4(b), p. 52 (the change of variables
  $(x : y : z) \mapsto (u^2 x + rz : u^3 y + s u^2 x + tz : z)$ and the relation $u^{12} \Delta' = \Delta$).
- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 42 (the preorder on integral equations (4.2.0) by the absolute value of the discriminant); p. 43 (Définition 4.2.1 of a
  minimal equation); p. 45, the table (4.2.6) of minimal equations, column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$,
  $\beta = -4$, $\gamma = 4$.
