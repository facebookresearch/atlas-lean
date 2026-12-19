# Noise sensitivity at a product of rates under small noisy influences

Let $f : \{-1, 1\}^n \to \{-1, 1\}$, $\delta \in [0, \tfrac12]$ and $\gamma \in [0, 1]$, and suppose every coordinate $i \in [n]$ has [noisy influence](noise-sensitivity-and-influences-on-the-boolean-cube.md) $\mathrm{Inf}_i^{(\sqrt{1 - \gamma})}[f] \le \kappa$. Then, with $\mathcal{Q}(t) = \frac14 \sqrt{t / \log(8/t)}$,

$$\mathrm{NS}_f(\gamma\delta) \ge \frac{\gamma}{2} \mathrm{NS}'_f\Bigl(\frac{\gamma}{2}\Bigr) \cdot \mathcal{Q}(\delta) - \delta^{1/4} \cdot \kappa^{\gamma/16}.$$

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Noise sensitivity lower bound from the level-1 weight](noise-sensitivity-lower-bound-from-level-one-weight.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.16 (Section 3.5), from Corollary 3.12 (Theorem 3.10 applied to a $\gamma$-random restriction, with Fact 3.1) and Corollary 3.15, which bounds $\mathbb{E}[\widehat{f_{R \mid z}}(\{i\})^4]$ through the hypercontractivity of a symmetric three-valued variable (Proposition 3.13 and Lemma 3.14).
