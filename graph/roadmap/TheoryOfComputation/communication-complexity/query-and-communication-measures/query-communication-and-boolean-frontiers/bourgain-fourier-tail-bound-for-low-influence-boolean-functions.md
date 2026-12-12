# Bourgain's Fourier tail bound for low-influence Boolean functions

There are universal constants $C_1, C_2 > 0$ such that for every integer $k \ge 2$ and every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$, with the [Fourier weights and influences](noise-sensitivity-and-influences-on-the-boolean-cube.md) $\mathrm{W}^{>k}[f] = \sum_{|S| > k} \widehat{f}(S)^2$, $\mathrm{Inf}_i^{\le k}[f] = \sum_{S \ni i,\, |S| \le k} \widehat{f}(S)^2$ and $\mathrm{Inf}_i^{(\rho)}[f] = \sum_{S \ni i} \rho^{|S| - 1} \widehat{f}(S)^2$:

1. if $\mathrm{Inf}_i^{\le k}[f] \le \operatorname{Var}[f]^5 C_1^{-k}$ for all $i \in [n]$, then $\mathrm{W}^{>k}[f] \ge \Omega(\operatorname{Var}[f]) / \sqrt{k}$;
2. if $\mathrm{Inf}_i^{(1 - 1/(C_2 k))}[f] \le \kappa \le \tfrac12$ for all $i \in [n]$, then

    $$\mathrm{W}^{>k}[f] \ge \frac{\operatorname{Var}[f]}{C_2 \sqrt{k} \log^{1.5} k} - \kappa^{1/(C_2 k)}.$$

The two items are [Fourier tail bound for Boolean functions with small low-degree influences](fourier-tail-bound-under-small-low-degree-influences.md) and [Fourier tail bound for Boolean functions with small noisy influences](fourier-tail-bound-under-small-noisy-influences.md).

## Remarks

The source's claims beyond the statement above. Kindler and O'Donnell quote: "Bourgain's Theorem. Let $f : \{-1,1\}^n \to \{-1,1\}$ satisfy $\mathrm{Var}[f] \ge \Omega(1)$ and $\mathrm{Inf}_i^{\le k}[f] \le k^{-O(k)}$ for all $i \in [n]$. Then $\sum_{|S| \ge k} \widehat{f}(S)^2 \ge \frac{1}{\sqrt{k}} \cdot \frac{1}{2^{\tilde{O}(\sqrt{\log k})}}$ for any $k \in \mathbb{N}$. (Bourgain's paper wrote simply $\frac{1}{k^{1/2+o(1)}}$; the more precise bound above is from [13].)" (Section 1), where Bourgain's paper is J. Bourgain, "On the distribution of the Fourier spectrum of Boolean functions", *Israel Journal of Mathematics* 131(1):269–276, 2002, and [13] is S. Khot and A. Naor, "Nonembeddability theorems via Fourier analysis", *Mathematische Annalen* 334(4):821–852, 2006.

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Fourier tail bound for Boolean functions with small low-degree influences](fourier-tail-bound-under-small-low-degree-influences.md)
- [Fourier tail bound for Boolean functions with small noisy influences](fourier-tail-bound-under-small-noisy-influences.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.2 (item 1) and Theorem 3.19 (item 2).
