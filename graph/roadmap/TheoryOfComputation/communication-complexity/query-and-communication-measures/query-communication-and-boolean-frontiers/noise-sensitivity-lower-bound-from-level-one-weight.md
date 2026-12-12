# Noise sensitivity lower bound from the level-1 weight

Let $f : \{-1, 1\}^n \to \{-1, 1\}$, $\delta \in [0, \tfrac12]$, $\omega[f] = \sum_{i=1}^n \widehat{f}(\{i\})^4$, and let $\mathcal{Q}(t) = \frac14 \sqrt{t / \log(8/t)}$ as in [Variation on a set of coordinates bounds its level-1 weight](variation-on-a-set-of-coordinates-bounds-its-level-one-weight.md). Then the [noise sensitivity](noise-sensitivity-and-influences-on-the-boolean-cube.md) of $f$ satisfies

$$\mathrm{NS}_f(\delta) \ge \frac12 \mathcal{Q}\bigl(\mathrm{W}^1[f] \cdot \delta\bigr) - \frac12 \mathcal{Q}\Bigl(\sqrt{\delta \cdot \omega[f]}\Bigr).$$

## Remarks

The source's claims beyond the statement above. Kindler and O'Donnell state, as the version of this result in their introduction: "Let $f : \{-1,1\}^n \to \{-1,1\}$ and let $\delta \in [0, \frac12]$. Suppose $\sum_{i=1}^n \widehat{f}(i)^2 \ge \Omega(1)$ and $|\widehat{f}(i)| \ll \sqrt{\delta}/\ln(1/\delta)$ for all $i \in [n]$. Then $\mathrm{NS}_f(\delta) \ge \Omega(\sqrt{\delta/\ln(1/\delta)})$." (Theorem 1.4). They also write: "Theorem 3.10 is almost sharp; e.g., for the majority function $\mathrm{Maj}_n$ we have $\mathrm{NS}_{\mathrm{Maj}_n}(\delta) = \Theta(\sqrt{\delta})$ (when $\delta \gg 1/\sqrt{n}$), $\mathrm{W}^1[\mathrm{Maj}_n] = \Theta(1)$, and $\omega[\mathrm{Maj}_n] = \Theta(1/n)$." (Remark 3.11).

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Variation on a set of coordinates bounds its level-1 weight](variation-on-a-set-of-coordinates-bounds-its-level-one-weight.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.10 (Section 3.4), a strengthening of Theorem 1.4, with Fact 3.1.
