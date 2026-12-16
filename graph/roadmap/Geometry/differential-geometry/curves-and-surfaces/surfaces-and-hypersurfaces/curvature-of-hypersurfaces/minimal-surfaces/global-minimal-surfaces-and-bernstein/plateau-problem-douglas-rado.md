# Douglas–Radó solution of Plateau's problem

Every rectifiable Jordan curve $\Gamma \subset \mathbb{R}^n$ ($n \ge 3$) bounds a branched conformal minimal disk $X : \overline{D} \to \mathbb{R}^n$ minimizing area among all finite-energy continuous maps ($W^{1,2}(D, \mathbb{R}^n) \cap C^0(\overline{D}, \mathbb{R}^n)$) tracing $\Gamma$ weakly monotonically along $\partial D$.

Let $\Gamma \subset \mathbb{R}^n$ ($n \ge 3$) be a simple closed rectifiable curve (of finite length $L(\Gamma) < \infty$), and let $D = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disk. Then there exists a map $X \in C^0(\overline{D}, \mathbb{R}^n) \cap C^\infty(D, \mathbb{R}^n)$ such that:

1. $X$ is harmonic on $D$ ($\Delta X = 0$) and weakly conformal on $D$ ($\|X_u\|^2 = \|X_v\|^2$ and $\langle X_u, X_v \rangle = 0$);
2. $X|_{\partial D} : \partial D \to \Gamma$ is a homeomorphism;
3. $X$ minimizes both the Dirichlet energy $E(X) = \frac{1}{2}\iint_D (\|X_u\|^2 + \|X_v\|^2)\,du\,dv$ and the area functional among all $W^{1,2}(D, \mathbb{R}^n) \cap C^0(\overline{D}, \mathbb{R}^n)$ maps sending $\partial D$ weakly monotonically onto $\Gamma$.

When $n = 3$, Osserman (true branch points) and Gulliver and Alt (false branch points) exclude interior branch points for area-minimizing solutions, so $X$ is a genuine minimal immersion on $D$.

## Depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Harmonic position in conformal parameters](../harmonic-position.md)

## Proof depends on

- [Area variation with the boundary held fixed](../area-variation.md)
- [Harmonic position in conformal parameters](../harmonic-position.md)
- [Convex hull property and nonexistence of closed minimal surfaces in Euclidean space](convex-hull-property-of-minimal-surfaces.md)

## Expansion

A complete expansion should establish:

1. The Courant–Lebesgue lemma controlling oscillation of finite-energy maps on concentric arcs near $\partial D$.
2. Normalization by three-point boundary conditions using Möbius automorphisms of $D$ to guarantee equicontinuity of energy-minimizing sequences along $\partial D$.
3. Extraction of a harmonic energy minimizer via weak $W^{1,2}$ compactness and lower semicontinuity of the Dirichlet integral.
4. Inner variations of the domain showing that a Dirichlet-energy minimizer is conformal, and Morrey's lemma yielding area minimality.
5. In $\mathbb{R}^3$, elimination of true interior branch points (Osserman) and false branch points (Gulliver, Alt).

## Sources

- J. Douglas, [*Solution of the problem of Plateau*](https://doi.org/10.1090/S0002-9947-1931-1501590-9), Trans. Amer. Math. Soc. 33 (1931), 263–321.
- T. Radó, [*On Plateau's problem*](https://doi.org/10.2307/1968237), Ann. of Math. (2) 31 (1930), 457–469.
- R. Osserman, [*A proof of the regularity everywhere of the classical solution to Plateau's problem*](https://doi.org/10.2307/1970637), Ann. of Math. (2) 91 (1970), 550–569.
- R. D. Gulliver II, [*Regularity of minimizing surfaces of prescribed mean curvature*](https://doi.org/10.2307/1970848), Ann. of Math. (2) 97 (1973), 275–305.
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 4, Theorem 4.1, pp. 139–152.
