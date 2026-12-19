# Stationary first gap of a continuous symmetric walk via ladder heights

The first-gap law tends to the law of the smaller of two independent first strict ascending ladder heights. No finite-variance assumption is needed.

Take a real walk starting at zero with i.i.d. increments of continuous symmetric density $f$. For $n\ge1$, let $d_{1,n}$ be the difference between the two largest values among $S_0,\dots,S_n$. Let $H=S_{\tau^+}$, where $\tau^+=\inf\{j\ge1:S_j>0\}$; for this symmetric walk the passage time is finite almost surely. If $H_1,H_2$ are independent with law $H$, the laws of $d_{1,n}$ converge in total variation to the law of $D=\min(H_1,H_2)$. This limiting law gives probability one to $(0,\infty)$.

Writing $U$ for the [ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md) of the walk, the survival function for every $\delta\ge0$ is

$$
\mathbb P(D>\delta)=\mathbb P(H>\delta)^2
=\left(\int_0^\infty f(\delta+y)U(y)\,dy\right)^2.
$$

Here the integral is the ordinary Lebesgue integral. In particular, the single ladder-height tail at zero is one: $\int_0^\infty f(y)U(y)\,dy=1$. The limit is a gap law, not a law of a maximum on an infinite trajectory.

## Expansion

State the limiting finite-dimensional gap result via the two independent Feller chains and their first ladder-height law. Isolate the single ladder-height survival formula in terms of the renewal function. This is a limit of laws without any assumption on the first or second moment of the increments.

- Prove that for a walk with i.i.d. real increments the laws of $d_{1,n}$ converge in total variation to the law of a variable $W_1$ with $\mathbb P(W_1>w)=\mathbb P(S_{\tau^+}>w)\,\mathbb P(-S_{\tau_0^-}>w)$ for $w>0$, where $\tau_0^-=\inf\{j\ge1:S_j\le0\}$ (Pitman and Tang, 2023, arXiv:2007.13991v2, Corollary 1.4 and §3.3).
- Prove that for i.i.d. increments with a continuous symmetric density, $-S_{\tau_0^-}$ has the law of $H=S_{\tau^+}$ (not covered in Pitman and Tang, 2023, arXiv:2007.13991v2, Corollary 1.4).
- Prove that $\mathbb P(H>\delta)=\int_0^\infty f(\delta+y)\,U(y)\,dy$ for every $\delta\ge0$ (stated without proof in Godrèche and Luck, 2025, arXiv:2502.18391v2, §2, Eq. (18)).

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Pollaczek–Spitzer transform of the ascending ladder renewal function](pollaczek-spitzer-ladder-renewal-transform.md)
- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/abs/2007.13991v2), Theorem 1.1(i), p. 2, and Corollary 1.4, Eq. (1.13), p. 4, of the authors' version, for total-variation convergence and the strict ascending/weak descending product. Theorem 1.3 gives the independent Feller chains. Under the continuous symmetric assumption the two ladder-height laws coincide.
- C. Godrèche and J.-M. Luck, *New insights into the distribution of the topmost gap in random walks and Lévy flights*, J. Stat. Mech. (2025), 073207, [arXiv:2502.18391v2](https://arxiv.org/abs/2502.18391v2), §2, Eqs. (3)–(4), (11)–(12), and (18), pp. 3–5 of the authors' version, for the symmetric minimum representation and the exact renewal integral.
