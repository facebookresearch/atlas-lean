# Dual maximizers on an irreducible component

Let $c$ be continuous, and let $\Gamma$ be finitely optimal for $c$ and regular and irreducible on an open interval $I$; write $J$ for the convex hull of $Y_\Gamma$. Then there are an upper semicontinuous $\varphi : I \to [-\infty, \infty[$, an upper semicontinuous $\psi : J \to [-\infty, \infty[$ and a measurable $\Delta : I \to \mathbb R$ with

$$\varphi(x) + \psi(y) + \Delta(x)(y - x) \le c(x, y) \quad (x \in I,\ y \in J),$$

with equality on $\Gamma$, such that

$$\psi(y) = \inf_{x} \bigl(c(x, y) - \varphi(x) - \Delta(x)(y - x)\bigr).$$

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Good functions exist on a regular irreducible finitely optimal set](good-functions-on-a-regular-irreducible-set.md)

## Proof route

From a $\Gamma$-good $\psi_0$ the proof sets $H(x, y)$ to the convex envelope in $y$ of $-\psi_0 + c(x, \cdot)$ on $Y_\Gamma$, $\varphi(x) = H(x, x)$ and $\Delta(x)$ its right derivative at $x$, and then replaces $\psi_0$ by $\psi(y) = \inf_x (c(x, y) - \varphi(x) - \Delta(x)(y - x))$, which is upper semicontinuous and agrees with $\psi_0$ on the relevant points. A proof must establish: the continuity on $I \times J$ of the truncated envelopes $H_n$, built from $-\psi_0 \vee (-n)$, from which upper semicontinuity of $\varphi$ follows; and the measurability of $\Delta$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.2, Proposition A.10 and its proof, with the construction (28) and (33).
