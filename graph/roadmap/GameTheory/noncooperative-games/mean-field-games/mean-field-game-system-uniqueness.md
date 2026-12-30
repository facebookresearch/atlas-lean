# Uniqueness for the mean field game system

Let $T > 0$. Assume that $F$ is uniformly bounded on $\mathbb{R}^d \times P_1$ (where $P_1$ is
the set of probability measures on $\mathbb{R}^d$ with finite first moment; no separate
boundedness of $G$, Lipschitz continuity of $F$ or $G$, or Hölder/moment hypothesis on $m_0$ is
required). Assume the Lasry–Lions monotonicity conditions

$$\int (F(x, m_1) - F(x, m_2))\, d(m_1 - m_2)(x) > 0 \ \ (m_1 \ne m_2), \qquad \int (G(x, m_1) - G(x, m_2))\, d(m_1 - m_2)(x) \ge 0 .$$

Then two classical solutions of the [mean field game system](mean-field-game-system.md) with
bounded $u$ and bounded $Du$ coincide.

Here each classical solution $(u, m)$ is continuous up to the endpoints $[0, T]$ and $C^2$ in space and $C^1$ in time on $(0, T)$ with jointly continuous $\partial_t u$, $Du$, $D^2 u$, $\partial_t m$, $Dm$, and $D^2 m$. The bounds on $u$ (on $[0, T]$) and $Du$ (on $(0, T)$) are an extra hypothesis beyond Theorem 3.6 (holding in the class of solutions constructed by Theorem 3.1), so in that respect the statement is narrower than the source's; see also the [one-shot case](eq-of-is-mean-field-equilibrium.md).

## Proof depends on

- [The Lasry–Lions identity](lasry-lions-identity.md)

## Background

- [Wasserstein distances](../../../MeasureTheory/optimal-transport/wasserstein-distances/README.md):
  the distance $W_1$ in the Lipschitz hypothesis.

Cardaliaguet's Theorem 3.6 assumes boundedness and Lipschitz continuity of $F$ and $G$ and Hölder continuity and finite second moment of $m_0$ (assumptions 1–3); the statement dropping those four premises (while keeping bounded $u$ and $Du$) is derived here.

## Sources

- J.-M. Lasry and P.-L. Lions, "Mean field games", Japan. J. Math. 2 (2007), 229–260.
- P. Cardaliaguet, *Notes on Mean Field Games (from P.-L. Lions' lectures at Collège de France)*, version of 27 September 2013, assumptions 1–3 before Theorem 3.1, conditions (17)–(18) and Theorem 3.6.
