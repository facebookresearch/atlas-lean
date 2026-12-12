# Fourier tail bound for Boolean functions with small noisy influences

There is a universal constant $C$ such that the following holds. Let $k \ge 2$ be an integer and $f : \{-1, 1\}^n \to \{-1, 1\}$, and suppose that every coordinate $i \in [n]$ has [noisy influence](noise-sensitivity-and-influences-on-the-boolean-cube.md) $\mathrm{Inf}_i^{(1 - 1/(Ck))}[f] \le \kappa \le \tfrac12$. Then

$$\mathrm{W}^{>k}[f] \ge \frac{1}{\sqrt{k}} \cdot \frac{1}{C \log^{1.5} k} \cdot \operatorname{Var}[f] - \kappa^{1/(Ck)}.$$

## Remarks

The source's claims beyond the statement above. Kindler and O'Donnell write: "Theorem 3.19 shows that if $f : \{-1,1\}^n \to \{-1,1\}$ has $\mathrm{W}^{>k}[f] \ll \frac{1}{\sqrt{k}}$ then $f$ must have at least one coordinate with large noisy-influence. As in Bourgain's paper, it is not hard to conclude that in fact $f$ must be close to a $k^{O(k)}$-junta (i.e., a function depending on at most $k^{O(k)}$ coordinates)." (Section 3.7), and: "Let $C$ be the constant from Theorem 3.20. Suppose $f : \{-1,1\}^n \to \{-1,1\}$, $k \ge 2$, $\epsilon \in (0,1)$, and $\mathrm{W}^{>k}[f] \le \frac{\epsilon}{2C\sqrt{k} \cdot \log^{1.5} k}$. Then $f$ is $\epsilon$-close to some $r$-junta, where $r = (k/\epsilon)^{O(k)}$." (Corollary 3.21).

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Noise sensitivity at a product of rates under small noisy influences](noise-sensitivity-under-small-noisy-influences.md)
- [Boolean analogue of Borell's noise sensitivity bound](boolean-analogue-of-borells-noise-sensitivity-bound.md)
- [Noise sensitivity derivative and the Fourier tail](noise-sensitivity-derivative-and-the-fourier-tail.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Theorem 3.19 and its proof (Section 3.6), which applies Theorem 3.16 with $\gamma = 1/k$ and a fixed $\delta_0$, Lemma 3.18, and Theorem 3.17 with $\delta = 1/(2k)$.
