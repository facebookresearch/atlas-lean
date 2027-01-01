# Noise sensitivity, Fourier weights and influences on the Boolean cube

Let $n \ge 1$ and give $\{-1, 1\}^n$ the uniform probability distribution.

- **Correlated strings and noise sensitivity.** For $\rho \in [-1, 1]$, random strings $x, y \in \{-1, 1\}^n$ are *$\rho$-correlated* when the pairs $(x_i, y_i)$ are mutually independent with $\mathbb{E}[x_i] = \mathbb{E}[y_i] = 0$ and $\mathbb{E}[x_i y_i] = \rho$. For $f : \{-1, 1\}^n \to \{-1, 1\}$ and $\delta \in [0, 1]$, the *noise sensitivity* is $\mathrm{NS}_f(\delta) = \Pr[f(x) \ne f(y)]$ for $(1 - 2\delta)$-correlated $x, y$: $x$ is uniform and $y$ negates each coordinate of $x$ independently with probability $\delta$.
- **Fourier weights.** Every $f : \{-1, 1\}^n \to \mathbb{R}$ is $f(x) = \sum_{S \subseteq [n]} \widehat{f}(S) \prod_{i \in S} x_i$ with [Fourier coefficients](../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md) $\widehat{f}(S)$. Its weight at level $j$ is $\mathrm{W}^j[f] = \sum_{|S| = j} \widehat{f}(S)^2$ and its tail weight beyond degree $k$ is $\mathrm{W}^{>k}[f] = \sum_{j > k} \mathrm{W}^j[f]$. For Boolean-valued $f$,

    $$\mathrm{NS}_f(\delta) = \frac12 \sum_{j = 0}^n \bigl(1 - (1 - 2\delta)^j\bigr)\, \mathrm{W}^j[f],$$

    and this formula defines $\mathrm{NS}_f(\delta)$ for every real-valued $f$. Its derivative is $\mathrm{NS}'_f(\delta) = \sum_{j=1}^n j (1 - 2\delta)^{j-1} \mathrm{W}^j[f]$, and the [noise stability](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-noise-stab.md) is $\mathrm{Stab}_\rho[f] = \sum_{j=0}^n \rho^j \mathrm{W}^j[f]$.
- **Influences.** The discrete derivative is $D_i f(x) = \tfrac12\bigl(f(x^{i \mapsto 1}) - f(x^{i \mapsto -1})\bigr) = \sum_{S \ni i} \widehat{f}(S) \prod_{j \in S \setminus \{i\}} x_j$. The *low-degree influence* and the *noisy influence* of coordinate $i$ are

    $$\mathrm{Inf}_i^{\le k}[f] = \sum_{|S| \le k,\ S \ni i} \widehat{f}(S)^2, \qquad \mathrm{Inf}_i^{(1 - \gamma)}[f] = \sum_{S \ni i} (1 - \gamma)^{|S| - 1} \widehat{f}(S)^2,$$

    and $\mathrm{I}^{(\rho)}[f] = \sum_i \mathrm{Inf}_i^{(\rho)}[f]$ is the total noisy influence.
- **Restrictions.** For $R \subseteq [n]$ and $z \in \{-1, 1\}^{\overline{R}}$, $\overline{R} = [n] \setminus R$, the restriction $f_{R \mid z} : \{-1, 1\}^R \to \mathbb{R}$ fixes the coordinates outside $R$ to $z$. The *variation* of $f$ on $R$ is $\mathrm{Vr}_R[f] = \mathbb{E}_z[\operatorname{Var}[f_{R \mid z}]] = \sum_{S \cap R \ne \emptyset} \widehat{f}(S)^2$, for uniform $z$. A *$\delta$-random restriction* $(R, z)$ puts each coordinate in $R$ independently with probability $\delta$ and draws $z$ uniformly.

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Section 3.1, with the formula (7) and Fact 3.1.
