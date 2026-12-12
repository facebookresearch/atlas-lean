# Universal Critical 2D Stochastic Heat Flow limit

Let $\mathcal{Z}^{(N)}$ be the rescaled partition flow associated with any disorder law and coupling sequence in the $\vartheta$-critical window. There is a unique random measure-valued flow

$$
\mathscr{Z}^{\vartheta}
=\bigl(\mathscr{Z}^{\vartheta}_{s,t}(dx,dy)\bigr)_{0\le s\le t}
$$

such that $\mathcal{Z}^{(N)}$ converges to $\mathscr{Z}^{\vartheta}$ in finite-dimensional distributions, with every component carrying the vague topology on locally finite positive measures on $\mathbb{R}^2\times\mathbb{R}^2$.

Explicitly, for every $k\ge1$, times $0\le s_i\le t_i$, compactly supported continuous functions $\varphi_i\in C_c(\mathbb{R}^2)$, and bounded continuous functions $\psi_i\in C_b(\mathbb{R}^2)$,

$$
\left(
\iint\varphi_i(x)\psi_i(y)\,\mathcal{Z}^{(N)}_{s_i,t_i}(dx,dy)
\right)_{i=1}^k
\xrightarrow{\ d\ }
\left(
\iint\varphi_i(x)\psi_i(y)\,\mathscr{Z}^{\vartheta}_{s_i,t_i}(dx,dy)
\right)_{i=1}^k.
$$

The law of $\mathscr{Z}^{\vartheta}$ is universal: it depends on the independent disorder variables only through the mean-zero, variance-one, and local exponential-moment assumptions used to define the critical window.

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [One-point uniqueness of the critical partition-function limit](critical-partition-function-one-point-uniqueness.md)

## Proof depends on

- [One-point uniqueness of the critical partition-function limit](critical-partition-function-one-point-uniqueness.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Theorem 1.1 and Theorem 9.1. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
