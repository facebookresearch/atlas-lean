# Douglas–Radó solution of Plateau's problem

Every rectifiable Jordan curve $\Gamma \subset \mathbb{R}^n$ ($n \ge 3$) bounds a branched conformal minimal disk $X : \overline{D} \to \mathbb{R}^n$ minimizing area among all finite-energy continuous maps ($W^{1,2}(D, \mathbb{R}^n) \cap C^0(\overline{D}, \mathbb{R}^n)$) tracing $\Gamma$ weakly monotonically along $\partial D$.

Let $\Gamma \subset \mathbb{R}^n$ ($n \ge 3$) be a simple closed rectifiable curve (of finite length $L(\Gamma) < \infty$), and let $D = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disk. Then there exists a map $X \in C^0(\overline{D}, \mathbb{R}^n) \cap C^\infty(D, \mathbb{R}^n)$ such that:

1. $X$ is harmonic on $D$ ($\Delta X = 0$) and weakly conformal on $D$ ($\|X_u\|^2 = \|X_v\|^2$ and $\langle X_u, X_v \rangle = 0$);
2. $X|_{\partial D} : \partial D \to \Gamma$ is a homeomorphism;
3. $X$ minimizes both the Dirichlet energy $E(X) = \frac{1}{2}\iint_D (\|X_u\|^2 + \|X_v\|^2)\,du\,dv$ and the area functional among all $W^{1,2}(D, \mathbb{R}^n) \cap C^0(\overline{D}, \mathbb{R}^n)$ maps sending $\partial D$ weakly monotonically onto $\Gamma$.

When $n = 3$, Osserman (true branch points) and Gulliver and Alt (false branch points) exclude interior branch points for area-minimizing solutions, so $X$ is a genuine minimal immersion on $D$.

## Depends on

- [Open unit disc](../../../../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Euclidean space $\mathbb{R}^n$](../../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../../../../Topology/topological-spaces/continuous-map.md)
- [Homeomorphism](../../../../../../../Topology/topological-spaces/homeomorphism.md)
- [Sobolev space $H^1(U)$](../../../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): apply the scalar definition to each coordinate on $D$.
- [Continuous differentiability on a set](../../../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Harmonic On](../../../../../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): apply harmonicity to the coordinate functions.

## Proof depends on

- [Courant–Lebesgue estimate for circular arcs](courant-lebesgue-estimate-for-circular-arcs.md): the smooth estimate used in the boundary compactness argument.

## Expansion

A complete expansion should establish:

1. Extend the smooth circular-arc estimate to finite-energy competitors, justifying the restrictions to almost every arc. Relate the length bound to boundary oscillation for weakly monotone traces on a rectifiable Jordan curve.
2. Normalization by three-point boundary conditions using Möbius automorphisms of $D$ to guarantee equicontinuity of energy-minimizing sequences along $\partial D$.
3. Extraction of a harmonic energy minimizer via weak $W^{1,2}$ compactness and lower semicontinuity of the Dirichlet integral.
4. Inner variations of the domain showing that a Dirichlet-energy minimizer is conformal, and Morrey's lemma yielding area minimality.
5. In $\mathbb{R}^3$, elimination of true interior branch points (Osserman) and false branch points (Gulliver, Alt).

## Related results

- [Area variation with the boundary held fixed](../area-variation.md): first variation for smooth immersions in three dimensions.
- [Harmonic position in conformal parameters](../harmonic-position.md): the conformal immersion criterion in three dimensions.
- [Convex hull property and nonexistence of closed minimal surfaces in Euclidean space](convex-hull-property-of-minimal-surfaces.md): a bound for the image of an immersed minimal surface.

## Sources

- Otis Chodosh, [*Introduction to Minimal Surfaces*](https://web.stanford.edu/~ochodosh/Math286-min-surf.pdf), Stanford Math 286, Winter 2025, dated September 15, 2025, §3, Lemma 3.13, p. 7, and its use in the proof of Theorem 3.14, pp. 7–8. The boundary curve in that theorem is smooth (p. 4). This citation covers the smooth step, not the full rectifiable-boundary statement.
- J. Douglas, [*Solution of the problem of Plateau*](https://doi.org/10.1090/S0002-9947-1931-1501590-9), Trans. Amer. Math. Soc. 33 (1931), 263–321 (not read; unverified).
- T. Radó, [*On Plateau's problem*](https://doi.org/10.2307/1968237), Ann. of Math. (2) 31 (1930), 457–469 (not read; unverified).
- R. Osserman, [*A proof of the regularity everywhere of the classical solution to Plateau's problem*](https://doi.org/10.2307/1970637), Ann. of Math. (2) 91 (1970), 550–569 (not read; unverified).
- R. D. Gulliver II, [*Regularity of minimizing surfaces of prescribed mean curvature*](https://doi.org/10.2307/1970848), Ann. of Math. (2) 97 (1973), 275–305 (not read; unverified).
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 4, Theorem 4.1, pp. 139–152 (not read; unverified).
