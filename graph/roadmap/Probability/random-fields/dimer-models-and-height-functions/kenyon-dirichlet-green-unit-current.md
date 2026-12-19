# Kenyon’s finite Dirichlet Green function with unit-current normalization

**Definition (Kenyon, §4.1, p. 10; §5.3, proof of Theorem 13, pp. 15–16).** Let $P_\varepsilon$ be a simply connected Temperleyan polyomino of lattice spacing $\varepsilon>0$. Let $H=B_0'(P_\varepsilon)$ be the black graph of [Kenyon’s boundary-data lemma](kenyon-discrete-coupling-boundary-data.md), with vertex set $V(H)=B_0(P_\varepsilon)\cup Y$ and boundary $Y$. The interior vertex set is $I=V(H)\setminus Y=B_0(P_\varepsilon)$. For a real-valued function $u$ on $V(H)$, the positive graph Laplacian at $w\in I$ is

$$\Delta u(w)=\sum_{z\sim_H w}\bigl(u(w)-u(z)\bigr),$$

where $z\sim_H w$ means that $z$ and $w$ are adjacent in $H$. The sum includes neighbors in $Y$. For $a\in I$, a function $g:V(H)\to\mathbb R$ is a Dirichlet Green function with source $a$ if it satisfies

$$\Delta g(w)=\delta_a(w)\qquad(w\in I),\qquad g(w)=0\qquad(w\in Y),$$

where $\delta_a(w)$ is one at $w=a$ and zero otherwise.

To read these equations as a network, take $u(w)$ to be the voltage at vertex $w$. Each edge has resistance one, so Ohm’s law gives the current from $w$ to $z$ as $u(w)-u(z)$. Kirchhoff’s current law equates the current injected from outside the network at an interior vertex to the sum of currents directed out along its incident edges. Thus any solution $g$ gives a voltage profile for one unit of current injected at $a$, zero injection at every other interior vertex, and voltage zero on $Y$. The injected unit has no lattice-spacing factor.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §4.1, p. 10 (definition of the black graph and its boundary), and §5.3, proof of Theorem 13, p. 15 (Green-function definition before Eq. (6) and the simply connected case after it) and p. 16 (unit-resistance network).
