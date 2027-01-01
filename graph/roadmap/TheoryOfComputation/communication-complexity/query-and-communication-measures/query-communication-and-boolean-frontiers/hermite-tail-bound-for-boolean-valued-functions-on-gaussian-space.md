# Hermite tail bound for Boolean-valued functions on Gaussian space

There is a universal constant $c > 0$ such that for every $d \ge 1$, every measurable $f : \mathbb{R}^d \to \{-1, 1\}$ and every integer $k \ge 1$, the [Hermite tail weight](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md) of $f$ beyond degree $k$ satisfies

$$\mathrm{W}^{>k}[f] \ge c \cdot \frac{\operatorname{Var}[f]}{\sqrt{k}},$$

that is, $\mathrm{W}^{>k}[f] \ge \Omega(\operatorname{Var}[f]) \cdot 1/\sqrt{k}$.

## Remarks

Kindler and O’Donnell (§2.4) give a halfspace through the origin as an example attaining the order of the bound.

## Depends on

- [Rotation sensitivity and Hermite weights in Gaussian space](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md)

## Proof depends on

- [Subadditivity of rejection in a Gaussian rotation test](../../../../Combinatorics/boolean-functions/hypercontractivity-moments-and-gaussian-analysis/gaussian-rotation-test.md): use $A=\{x:f(x)=1\}$.
- [Rotation sensitivity at the angles $\pi/(2\ell)$](rotation-sensitivity-at-the-angles-pi-over-two-l.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 2.9 (Section 2.4), proved from Theorem 1.1 with $\ell = 2$ ($\mathrm{RS}_f(\varepsilon) \ge \frac12 \mathrm{RS}_f(2\varepsilon)$, the two-term case of Theorem 2.4), Theorem 2.5 for $\varepsilon$ of the form $\pi/(4m)$, and the formula $\mathrm{RS}_f(\varepsilon) = \tfrac12 \sum_{j \ge 0} (1 - \cos^j \varepsilon)\, \mathrm{W}^j[f]$, equation (3).
