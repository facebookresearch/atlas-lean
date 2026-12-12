# Convergence of TASEP to the KPZ fixed point

Under the 1:2:3 scaling, the TASEP height function converges to the KPZ fixed point, jointly at finitely many times.

For $\varepsilon > 0$ let

$$
h^\varepsilon(t, x) = \varepsilon^{1/2} \bigl[h_{2\varepsilon^{-3/2} t}(2\varepsilon^{-1} x) + \varepsilon^{-3/2} t\bigr]
$$

be the 1:2:3 rescaled height function of TASEP. Let $h_0 \in \mathrm{UC}$, and choose TASEP initial data depending on $\varepsilon$ so that $h^\varepsilon(0, \cdot) \to h_0$ in $\mathrm{UC}$ as $\varepsilon \to 0$. Then for each $0 < t_1 < \dots < t_m$, $(h^\varepsilon(t_1, \cdot), \dots, h^\varepsilon(t_m, \cdot))$ converges in distribution in $\mathrm{UC}^m$ to the KPZ fixed point $(\mathfrak{h}(t_1, \cdot), \dots, \mathfrak{h}(t_m, \cdot))$ with $\mathfrak{h}(0, \cdot) = h_0$. The initial data may be random and converge in distribution in $\mathrm{UC}$, provided they are independent of the randomness that drives the evolution.

## Depends on

- [KPZ fixed point](fixed-point-transition-data/kpz-fixed-point.md)

## Proof depends on

- [KPZ fixed point](fixed-point-transition-data/kpz-fixed-point.md)
- [Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation](../interacting-particle-systems/johansson-exponential-last-passage-tracy-widom.md)

## Expansion

Decompose the TASEP convergence into three stages:
1. **Biorthogonal TASEP transition formula:** derive the finite-time multi-point Fredholm determinant formula for TASEP from general initial data via Sasamoto–Borodin–Ferrari–Prähofer.
2. **1:2:3 scaling limit of TASEP (Matetski–Quastel–Remenik):** pass to the scaling limit of the TASEP Fredholm kernel to construct the KPZ fixed point transition semigroup on $\mathrm{UC}$.
3. **Directed landscape variational representation:** express $\mathfrak{h}(t, x)$ as the supremum of $\mathfrak{h}_0(y) + \mathcal{L}(0, y; t, x)$ via the Airy sheet and directed landscape.

## Sources

- K. Matetski, J. Quastel, and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, arXiv:1701.00018, (3.1) and Theorem 3.13.
