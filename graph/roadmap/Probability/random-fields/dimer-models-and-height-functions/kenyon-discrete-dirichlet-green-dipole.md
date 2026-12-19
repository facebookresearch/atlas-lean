# Discrete Dirichlet Green-function formula for Kenyon’s coupling function

Let $P_\varepsilon$ be a simply connected [Temperleyan polyomino](kenyon-temperleyan-polyomino-and-approximation.md) with a domino tiling, and let $M_\varepsilon$ be its interior dual. On the finite Dirichlet graph $B_0'(P_\varepsilon)$ with boundary $Y$ of [Kenyon’s boundary-data lemma](kenyon-discrete-coupling-boundary-data.md), write $G_\varepsilon(a,w)$ for the positive graph Laplacian Green function, with $\Delta_wG_\varepsilon(a,w)=\delta_a(w)$ at interior sites and $G_\varepsilon(a,w)=0$ on $Y$.

For a white site $v\in W_0$ with $v\pm\varepsilon$ in the interior of that Dirichlet graph, and $w\in B_0\cap M_\varepsilon$,

$$\operatorname{Re}C_\varepsilon(v,w)=G_\varepsilon(v+\varepsilon,w)-G_\varepsilon(v-\varepsilon,w).$$

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)
- [Kenyon’s finite Dirichlet Green function with unit-current normalization](kenyon-dirichlet-green-unit-current.md)

## Proof depends on

- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)

## Expansion

The [finite Dirichlet Green-function definition](kenyon-dirichlet-green-unit-current.md) specifies the positive graph Laplacian, the zero boundary values on $Y$, and the unit point source. Establish existence and uniqueness for this finite Dirichlet problem to identify the real part of the coupling function with the difference of the two point-source solutions.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §4.1, Lemma 9, pp. 10–11, and §5.3, Eq. (6) and the immediately following simply connected case in the proof of Theorem 13, p. 15.
