# Smirnov's harmonic limits in equilateral-triangle coordinates

Use the [separation observables](smirnov-color-switching-separation.md) in a bounded Jordan domain $D$ with three boundary markings and uniformly converging marked discrete domains. Let $\Phi$ be the conformal map onto a unit-side equilateral triangle taking the markings to the corresponding vertices. For each vertex indexed by $\beta$, let $h_\beta$ be the affine coordinate that is one at that vertex and zero on the opposite side.

The continuous interpolants of the observables converge uniformly on $\overline D$ to $h_\beta\circ\Phi$. The limit triple is characterized among continuous nonnegative triples on $\overline D$ by two conditions: for every interior triangular contour $\Gamma$ and every $\beta$,

$$
\int_\Gamma f_{\tau\beta}(z)\,dz=\tau\int_\Gamma f_\beta(z)\,dz;
$$

on the closed arc opposite $a_\beta$, $f_\beta=0$ and $f_{\tau\beta}+f_{\tau^2\beta}=1$. In particular the limit functions are harmonic in $D$. The boundary conditions use continuous boundary values; they do not assume differentiability of the Jordan curve.

## Depends on

- [Smirnov's separation events and color-switching identity](smirnov-color-switching-separation.md)
- [Box-crossing control of Smirnov's separation observables](smirnov-observable-holder-bound.md)
- [Cardy's conformal crossing formula in Carleson's coordinates](cardy-carleson-conformal-crossing-formula.md)

## Proof depends on

- [Rotated contour comparison for Smirnov's observables](smirnov-rotated-contour-comparison.md)

## Expansion

- Prove that a continuous function $g$ on a domain $D\subseteq\mathbb C$ whose integral over every triangular contour in $D$ vanishes is holomorphic in $D$ (used without proof in Sun, 2011, §3.4, proof of Lemma 3.11, p. 178).
- Prove that if a continuous triple $(h_1,h_2,h_3)$ on $\overline D$ satisfies $\int_C h_{j+1}\,dz=\zeta\int_C h_j\,dz$ for every triangular contour $C$ in $D$, with $\zeta=e^{2\pi i/3}$, then $h_1+\zeta h_2+\zeta^2h_3$ and $h_1+h_2+h_3$ are holomorphic in $D$ (Sun, 2011, §3.4, proof of Lemma 3.11, p. 178).
- Prove that if such a triple also satisfies $h_j=0$ and $h_{j+1}+h_{j+2}=1$ on each marked arc $A_j$, then $h_1+h_2+h_3\equiv1$ on $\overline D$ (Sun, 2011, §3.4, proof of Lemma 3.11, p. 178).
- Prove that a function holomorphic in a Jordan domain $D$ and continuous on $\overline D$, whose restriction to $\partial D$ traverses the boundary of a Jordan domain $\Delta$ once in the positive sense, is a conformal equivalence of $D$ with $\Delta$ (used without proof in Sun, 2011, §3.4, proof of Lemma 3.11, p. 178, citing E. M. Stein and R. Shakarchi, *Complex Analysis*, 2003, Theorem 4.1).
- Prove that a uniformly bounded, uniformly equicontinuous sequence of continuous real functions on the [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) set $\overline D$ has a uniformly convergent subsequence (used without proof in Sun, 2011, §3.4, proof of Theorem 3.5, p. 178).
- Add pages, each with its source, for the steps of the proof that no page states: the triangle form of Morera's theorem (vanishing integrals over triangular contours give local primitives), applied to $f_1+\tau f_\tau+\tau^2f_{\tau^2}$ and $f_1+f_\tau+f_{\tau^2}$, with the maximum principle to obtain $f_1+f_\tau+f_{\tau^2}\equiv1$; the argument principle for a function continuous on the closure of a Jordan domain, which identifies the first combination as the conformal equivalence onto the triangle, by approximation with interior curves; the Arzelà–Ascoli theorem for subsequential uniform limits; and, as a page of its own, Beffara's uniqueness lemma for the limit triple.

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, §3.4, Lemma 3.11 and the proof of Theorem 3.5, p. 178, for the characterization and uniform convergence; the following Carleson-form corollary identifies the triangle coordinates.
- S. Smirnov, [*Critical percolation in the plane*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2, Theorem 1, Remark 1, and Lemma 2.4, for the harmonic-observable limit.
