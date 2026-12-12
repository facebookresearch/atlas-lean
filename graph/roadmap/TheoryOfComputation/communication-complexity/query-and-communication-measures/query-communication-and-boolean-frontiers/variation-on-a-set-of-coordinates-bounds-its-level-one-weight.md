# Variation on a set of coordinates bounds its level-1 weight

Let $\mathcal{Q} : [0, 1] \to \mathbb{R}$ be $\mathcal{Q}(t) = \frac14 \sqrt{t / \log(8/t)}$, which is increasing, concave and subadditive with $\mathcal{Q}(0) = 0$. For every $f : \{-1, 1\}^n \to \{-1, 1\}$ and every $R \subseteq [n]$, the [variation](noise-sensitivity-and-influences-on-the-boolean-cube.md) of $f$ on $R$ satisfies

$$\mathrm{Vr}_R[f] \ge \mathcal{Q}\Bigl(\sum_{j \in R} \widehat{f}(\{j\})^2\Bigr).$$

A stronger sufficient bound is $\sum_{j \in R} \widehat{f}(\{j\})^2 \le \psi^2(\mathrm{Vr}_R[f])$ with $\psi(t) = 3t\sqrt{\log(2/t)}$ for $t>0$ and $\psi(0)=0$; for $R = [n]$ this is the level-1 inequality.

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Proof depends on

- [Level-1 inequality for Boolean functions](level-one-inequality-for-boolean-functions.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Propositions 3.4 and 3.5, Definition 3.6, Facts 3.7 and 3.8, and Lemma 3.9 (Section 3.3).
