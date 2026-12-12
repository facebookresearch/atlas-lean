# The discriminant of the equation of $X_0(24)$

Let $W$ be the Weierstrass equation over $\mathbb{Z}$

$$y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6, \qquad (a_1, a_2, a_3, a_4, a_6) = (0, -1, 0, -4, 4),$$

that is $y^2 = x^3 - x^2 - 4x + 4$, with the quantities $b_2 = a_1^2 + 4a_2$, $b_4 = a_1 a_3 + 2a_4$, $b_6 = a_3^2 + 4a_6$,
$b_8 = b_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2$ and the discriminant

$$\Delta = -b_2^2 b_8 - 8b_4^3 - 27b_6^2 + 9b_2 b_4 b_6.$$

Then $b_2 = -4$, $b_4 = -8$, $b_6 = 16$, $b_8 = -32$, and

$$\Delta = 2304 = 2^8 \cdot 3^2.$$

In particular $\Delta \neq 0$, and no twelfth power $p^{12}$ of a prime $p$ divides $\Delta$.

## Depends on

This node has no prerequisites.

## Proof depends on

Its proof is the computation from the formulas above (Milne, p. 52), which agrees with Ligozat's table (6.3.4) (p. 71).

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version, <https://jmilne.org/math/Books/EC2.pdf>, cited by the page
  numbers printed in that version: Chapter II, p. 52 (the quantities $b_2$, $b_4$, $b_6$, $b_8$ and $\Delta$ attached to a
  Weierstrass equation (11)).
- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 45, the table (4.2.6), column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$; p. 71, the table
  (6.3.4) of the modular elliptic curves, row $24$: the discriminant of a minimal equation is $2^8 3^2$.
