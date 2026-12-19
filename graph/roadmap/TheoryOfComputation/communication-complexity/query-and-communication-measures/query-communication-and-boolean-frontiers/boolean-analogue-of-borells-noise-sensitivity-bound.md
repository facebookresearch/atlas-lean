# Boolean analogue of Borell's noise sensitivity bound

Let $f : \{-1, 1\}^n \to \{-1, 1\}$ and $\delta \in [0, \tfrac12]$, and suppose every coordinate $i \in [n]$ has [noisy influence](noise-sensitivity-and-influences-on-the-boolean-cube.md) $\mathrm{Inf}_i^{(\sqrt{1 - \delta})}[f] \le \kappa$. Then

$$\mathrm{NS}_f(\delta) \ge \frac{\sqrt{\delta}}{10 \log^{1.5}(8/\delta)} \cdot \operatorname{Var}[f] - \delta^{1/4} \kappa^{\delta/16}.$$

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Noise sensitivity at a product of rates under small noisy influences](noise-sensitivity-under-small-noisy-influences.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.17 and its proof (Section 3.6), which applies Theorem 3.16 with $\gamma = 2^{-j}$ to a dyadic difference $\mathrm{NS}_f(2^{-j}) - \mathrm{NS}_f(2^{-(j+1)})$ of size at least $\operatorname{Var}[f] / (2.5 \log(8/\delta))$, and otherwise finds $\mathrm{NS}_f(\delta) \ge 0.1 \operatorname{Var}[f]$.
