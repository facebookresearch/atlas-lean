# Approximation of UC profiles by rescaled TASEP initial data

Every upper semicontinuous height profile with at most linear growth is a limit, in the topology of local UC convergence, of 1:2:3-rescaled TASEP initial height functions.

A TASEP configuration is a family of particle positions $\cdots < X(2) < X(1) < X(0) < X(-1) < X(-2) < \cdots$ in $\mathbb{Z} \cup \{-\infty, \infty\}$; particles placed at $\pm\infty$ allow left- or right-finite configurations. Let $X^{-1}(u) := \min\{k \in \mathbb{Z} : X(k) \le u\}$ be the label of the rightmost particle at or to the left of $u$. The height function of $X$ is

$$
h(z) := -2\bigl(X^{-1}(z - 1) - X^{-1}(-1)\bigr) - z \qquad (z \in \mathbb{Z}),
$$

so that $h(0) = 0$ and $h(z + 1) - h(z)$ is $1$ if there is a particle at $z$ and $-1$ otherwise. For $\varepsilon > 0$, its 1:2:3 rescaling at time $0$ is $h^\varepsilon(0, x) := \varepsilon^{1/2} h(2\varepsilon^{-1} x)$, extended from the lattice to all $x \in \mathbb{R}$ as a piecewise constant upper semicontinuous function.

Then for every $\mathfrak{h}_0 \in \mathrm{UC}$ ([UC](../uc.md)) there are TASEP configurations $X^\varepsilon$, $\varepsilon > 0$, whose rescaled height functions converge to it in $\mathrm{UC}$ ([Locally UCConverges](../locally-ucconverges.md)):

$$
h^\varepsilon(0, \cdot) \longrightarrow \mathfrak{h}_0 \qquad \text{in } \mathrm{UC} \text{ as } \varepsilon \to 0.
$$

## Expansion

Matetski, Quastel and Remenik sketch the proof in two steps (§3.2, p. 15), which a good expansion adds as pages:

1. **Profiles finite at finitely many points:** every $\mathfrak{h}_0 \in \mathrm{UC}$ is a limit in $\mathrm{UC}$ of functions that are finite at finitely many points and $-\infty$ elsewhere.
2. **Densely packed blocks:** each such function is a limit of rescaled initial height functions of configurations whose particles are densely packed in blocks.

## Depends on

- [UC](../uc.md)
- [Locally UCConverges](../locally-ucconverges.md)

## Proof depends on

- [UC](../uc.md)
- [Locally UCConverges](../locally-ucconverges.md)

## Sources

- K. Matetski, J. Quastel, and D. Remenik, [*The KPZ fixed point*](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), Acta Math. 227 (2021), 115–203. In [arXiv:1701.00018v3](https://arxiv.org/pdf/1701.00018v3), see TASEP configurations and the height function (2.1) (§2, p. 4); the rescaling (3.1) and the equivalence of (3.2) with the convergence (3.4) of the rescaled particle positions (§3, p. 13); the state space $\mathrm{UC}$ (§3.1, pp. 13–14); and the approximation statement, its sketch and the piecewise constant extension (§3.2, p. 15).
