# Smirnov's harmonic limits in equilateral-triangle coordinates

Use the [separation observables](smirnov-color-switching-separation.md) in a bounded Jordan domain $D$ with three distinct boundary markings $a_1,a_\tau,a_{\tau^2}$ in counterclockwise order, where $\tau=e^{2\pi i/3}$. Take marked discrete domains converging uniformly as in that setup. Let $\Phi$ map $D$ conformally onto a unit-side equilateral triangle, taking the markings to the corresponding vertices. The [standard normalization](is-normalized-triangle-map.md) uses $0,1,e^{i\pi/3}$, respectively. For each $\beta\in\{1,\tau,\tau^2\}$, let $h_\beta$ be the affine coordinate equal to one at $\Phi(a_\beta)$ and zero on the opposite side.

As the mesh $\delta$ tends to zero, the [continuous interpolants](smirnov-observable-holder-bound.md) $g^\delta_\beta$ converge uniformly on $\overline D$ to $h_\beta\circ\Phi$. Among continuous nonnegative triples on $\overline D$, this is the unique triple satisfying [Beffara's contour and boundary conditions](identifying-the-harmonic-limit/beffara-conditions.md). The limit functions are harmonic in $D$. The boundary conditions use continuous boundary values; they do not assume differentiability of the Jordan curve.

## Depends on

- [Smirnov's separation events and color-switching identity](smirnov-color-switching-separation.md)
- [Box-crossing control of Smirnov's separation observables](smirnov-observable-holder-bound.md)
- [Conformal homeomorphism of closures](is-conformal-homeomorph.md)
- [Normalized triangle map](is-normalized-triangle-map.md)
- [Contour and boundary conditions for Beffara's triple](identifying-the-harmonic-limit/beffara-conditions.md)
- [Harmonic functions](../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Arzelà–Ascoli for sequences](../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Rotated contour comparison for Smirnov's observables](smirnov-rotated-contour-comparison.md)
- [Beffara's uniqueness lemma](identifying-the-harmonic-limit/beffara-uniqueness.md)
- [The further-subsequence test for a prescribed limit](../../../Topology/not-yet-classified/further-subsequence-criterion/tendsto-iff-all-subseq-have-further-subs.md)

## Expansion

Separate the passage from discrete contour sums to integrals around a fixed interior triangle (Sun, §3.4, proof of Theorem 3.5) from the boundary estimates. Link the identification of the affine coordinates under the change from Beffara's triangle with vertices $1,\tau,\tau^2$ to the unit-side normalization above. Werner's general-domain argument gives the unit-side coordinates (§2.2, p. 24).

## Related topics

- [Cardy's conformal crossing formula in Carleson's coordinates](cardy-carleson-conformal-crossing-formula.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://arxiv.org/pdf/0911.0063v2#page=24), *Probability Surveys* 8 (2011), 155–209, §§3.1–3.3, Definitions 3.1–3.4 and (3.1), pp. 170–173, for the setup; §3.4, Lemma 3.11 and the proof of Theorem 3.5, p. 178, for the characterization and uniform convergence.
- W. Werner, [*Lectures on two-dimensional critical percolation*](https://arxiv.org/pdf/0710.0856v3#page=28), lecture notes, arXiv:0710.0856v3 (2008), §2.1, p. 19, and §2.2, pp. 23–24, for the unit-side normalization and the normalized distances to the opposite sides in the general-domain argument.
- S. Smirnov, [*Critical percolation in the plane*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2, Remark 1, p. 4, Theorem 1, p. 5, and Lemma 2.4, pp. 9–10, for the harmonic-observable limit.
