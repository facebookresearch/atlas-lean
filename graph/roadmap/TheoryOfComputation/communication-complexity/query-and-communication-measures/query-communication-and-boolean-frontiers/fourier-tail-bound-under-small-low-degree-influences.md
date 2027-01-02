# Fourier tail bound for Boolean functions with small low-degree influences

There is a large universal constant $C$ such that the following holds. Let $k \ge 2$ be an integer and $f : \{-1, 1\}^n \to \{-1, 1\}$, and suppose that every coordinate $i \in [n]$ has [low-degree influence](noise-sensitivity-and-influences-on-the-boolean-cube.md)

$$\mathrm{Inf}_i^{\le k}[f] \le \kappa = \operatorname{Var}[f]^5 \cdot C^{-k}.$$

Then the Fourier tail weight of $f$ beyond degree $k$ satisfies $\mathrm{W}^{>k}[f] \ge \Omega(\operatorname{Var}[f]) \cdot 1/\sqrt{k}$: there is a universal constant $c > 0$ with $\mathrm{W}^{>k}[f] \ge c \operatorname{Var}[f] / \sqrt{k}$.

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Hermite tail bound for Boolean-valued functions on Gaussian space](hermite-tail-bound-for-boolean-valued-functions-on-gaussian-space.md)

## Expansion

The proof transfers the [Hermite tail bound](hermite-tail-bound-for-boolean-valued-functions-on-gaussian-space.md) to the cube with the Invariance Principle of Mossel, O'Donnell and Oleszkiewicz (*Annals of Mathematics* 171(1), 2010, Theorem 3.19), which still needs its own page. Break it into:

1. *Invariance for low-influence polynomials*: state Theorem 3.19 of Mossel, O'Donnell and Oleszkiewicz, with its bounds (27), for the functional $\xi(t) = (t - \operatorname{sgn}(t))^2 = 1 + t^2 - 2|t|$, where $\operatorname{sgn}(0) = 1$, and (28), in Lévy distance, for a multilinear polynomial of degree at most $k$ whose influences are at most $\kappa$, evaluated on uniform bits and on standard Gaussians.
2. *Transfer of the tail*: with $g = f^{\le k}$, which has $\mathrm{Inf}_i[g] \le \kappa$, bound $\mathrm{W}^{>k}[f] = \mathbb{E}[(f - g)^2] \ge \mathbb{E}[\xi(g(x))]$, move to Gaussian inputs at a cost $O(10^{k/4} \kappa^{1/4})$, and apply the Hermite tail bound to $h = \operatorname{sgn}(g)$.
3. *Variance comparison*: show $\operatorname{Var}[h] \ge \Omega(\operatorname{Var}[f])$ from the Lévy-distance bound, or else $\mathrm{W}^{>k}[f] \ge \operatorname{Var}[f]/36$ directly, and choose $C$.

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.2 and its proof (Section 3.2).
