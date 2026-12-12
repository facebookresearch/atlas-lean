# Coarse-graining approximation for critical 2D polymer partition functions

Fix $\vartheta\in\mathbb{R}$ and let $\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)$ be the averaged rescaled partition function in the $\vartheta$-critical window. For $0<\varepsilon<1$, partition time into intervals of length $\varepsilon N$ and space into boxes of side $\sqrt{\varepsilon N}$. Put

$$
K_\varepsilon:=(\log \varepsilon^{-1})^6,
\qquad
M_\varepsilon:=\log\log \varepsilon^{-1}.
$$

Let $\Theta^{\mathrm{cg}}_{N,\varepsilon}$ be the centered block variables obtained by summing the microscopic polynomial-chaos weights over one block, or over two blocks whose time separation is at most $K_\varepsilon$ and whose spatial separation is at most $M_\varepsilon$ diffusive block lengths, as in equations (4.5) and (4.11) of the source. Let
$\mathcal{Z}^{\mathrm{cg}}_{\varepsilon,t}(\varphi,\psi\mid\Theta^{\mathrm{cg}}_{N,\varepsilon})$ be the multilinear block polynomial of equation (4.8), with no two consecutive short block gaps.

For every $T>0$ there is $C=C(T)<\infty$ such that, for all sufficiently small $\varepsilon$,

$$
\limsup_{N\to\infty}
\left\|\mathcal{Z}^{(N)}_{0,t}(\varphi,\psi)
-\mathcal{Z}^{\mathrm{cg}}_{\varepsilon,t}
 (\varphi,\psi\mid\Theta^{\mathrm{cg}}_{N,\varepsilon})\right\|_{L^2}^2
\le C\left(
\|\varphi\|_{G_{K_\varepsilon\varepsilon}}^2
+\frac{\|\varphi\|_{G_T}^2}{\sqrt{\log \varepsilon^{-1}}}
\right)\|\psi\|_\infty^2,
$$

uniformly for $0\le t\le T$, $\psi\in L^\infty(\mathbb{R}^2)$, and $\varphi$ with $\|\varphi\|_{G_T}<\infty$. In particular the right-hand side tends to zero as $\varepsilon\downarrow0$.

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)

## Proof depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Theorem 4.7, equations (4.2), (4.5), (4.8), (4.11)–(4.12), and Sections 5.1–5.3. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
