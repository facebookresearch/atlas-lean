# Subadditivity of Gaussian rotation sensitivity

Let $d \ge 1$ and let $f : \mathbb{R}^d \to \{-1, 1\}$ be measurable. For all $\ell \ge 1$ and $\varepsilon_1, \dots, \varepsilon_\ell \in \mathbb{R}$, the [rotation sensitivity](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md) satisfies

$$\mathrm{RS}_f(\varepsilon_1 + \dots + \varepsilon_\ell) \le \mathrm{RS}_f(\varepsilon_1) + \dots + \mathrm{RS}_f(\varepsilon_\ell).$$

## Depends on

- [Rotation sensitivity and Hermite weights in Gaussian space](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 2.4 (Section 2.2), proved by the union bound along $Z(\theta) = \cos(\theta) X + \sin(\theta) Y$ for independent standard Gaussians $X, Y$.
