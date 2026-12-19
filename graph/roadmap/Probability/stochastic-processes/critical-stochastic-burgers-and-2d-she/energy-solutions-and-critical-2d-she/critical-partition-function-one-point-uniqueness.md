# One-point uniqueness of the critical partition-function limit

Let $\mathcal{Z}^{(N)}$ be the rescaled partition flow in the $\vartheta$-critical window. For $\varphi\in C_c(\mathbb{R}^2)$ and bounded continuous $\psi\in C_b(\mathbb{R}^2)$, define

$$
\mathcal{Z}_N(\varphi,\psi)
:=\iint \varphi(x)\psi(y)\,\mathcal{Z}^{(N)}_{0,1}(dx,dy).
$$

Then $\mathcal{Z}_N(\varphi,\psi)$ converges in distribution as $N\to\infty$ through $N\in2\mathbb{N}$, and the limiting distribution is unique. Equivalently, for every bounded function $f:\mathbb{R}\to\mathbb{R}$ with bounded first three derivatives, the sequence

$$
\mathbb{E}[f(\mathcal{Z}_N(\varphi,\psi))]
$$

is Cauchy. The proof approximates $\mathcal{Z}_N$ in $L^2$ by one common multilinear coarse-grained model and uses the locally dependent Lindeberg principle together with uniform higher-moment bounds for its derivatives.

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)
- [Coarse-graining approximation for critical 2D polymer partition functions](critical-polymer-coarse-graining-approximation.md)
- [Higher-moment control for critical 2D polymer partition functions](critical-polymer-higher-moment-control.md)
- [Lindeberg principle for locally dependent multilinear polynomials](locally-dependent-multilinear-lindeberg-principle.md)

## Proof depends on

- [Coarse-graining approximation for critical 2D polymer partition functions](critical-polymer-coarse-graining-approximation.md)
- [Higher-moment control for critical 2D polymer partition functions](critical-polymer-higher-moment-control.md)
- [Lindeberg principle for locally dependent multilinear polynomials](locally-dependent-multilinear-lindeberg-principle.md)

## Expansion

Expand the remaining source proof through Lemma 7.2's fourth-moment bounds for the coarse-grained disorder variables, Theorem 8.1's fourth-moment bound for the multilinear coarse-grained model, and Section 9's locally dependent Lindeberg argument, including Lemmas 9.3–9.4 and Remark 9.5's finite-dimensional extension.

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Proposition 9.2, equations (9.2)–(9.12), and Lemmas A.2–A.4. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
