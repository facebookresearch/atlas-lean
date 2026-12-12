# Rotation sensitivity at the angles $\pi/(2\ell)$

Let $d \ge 1$, let $f : \mathbb{R}^d \to \{-1, 1\}$ be measurable and let $\varepsilon = \pi/(2\ell)$ for an integer $\ell \ge 1$. Then the [rotation sensitivity](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md) of $f$ satisfies

$$\mathrm{RS}_f(\varepsilon) \ge \frac{\varepsilon}{\pi} \cdot \operatorname{Var}[f].$$

In particular, if $A \subseteq \mathbb{R}^d$ has Gaussian volume $\tfrac12$ then $\mathrm{RS}_A(\varepsilon) \ge \varepsilon/\pi$; and if $f$ is odd ($f(-x) = -f(x)$) the inequality holds for every $\varepsilon = \pi/\ell$, $\ell \ge 1$.

## Remarks

The source's claims beyond the statement above. Kindler and O'Donnell write: "It is easy to see that our proof of $\mathrm{RS}_A(\epsilon) \ge \frac{\epsilon}{\pi}$ indeed has equality when $A$ is a halfspace through the origin." (Remark 2.6).

## Depends on

- [Rotation sensitivity and Hermite weights in Gaussian space](rotation-sensitivity-and-hermite-weights-in-gaussian-space.md)

## Proof depends on

- [Subadditivity of Gaussian rotation sensitivity](subadditivity-of-gaussian-rotation-sensitivity.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 2.5 (Section 2.2), from Theorem 2.4 with $\varepsilon_1 = \dots = \varepsilon_\ell$ and Fact 2.3 ($\mathrm{RS}_f(\pi/2) = \tfrac12 \operatorname{Var}[f]$, and $\mathrm{RS}_f(\pi) = 1$ for odd $f$).
