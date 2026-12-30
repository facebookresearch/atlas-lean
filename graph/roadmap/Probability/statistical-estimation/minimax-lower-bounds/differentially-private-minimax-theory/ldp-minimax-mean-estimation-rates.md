# Minimax rates for multidimensional mean estimation under local differential privacy

For $d$-dimensional mean estimation from $n$ i.i.d. observations supported on an $\ell_p$-ball $B_p(R)$ ($p \in [1, 2]$) under non-interactive $\varepsilon$-local differential privacy ($\varepsilon \in [0, 1]$), the minimax squared $\ell_2$ risk scales as $\Theta(R^2 \min(1, d / (n \varepsilon^2)))$ for $p = 2$ and asymptotically as $\Theta(R^2 d / (n \varepsilon^2))$ for all $p \in [1, 2]$.

Let $d \ge 1$, $n \ge 1$, $R > 0$, $p \in [1, 2]$, and $\varepsilon \in [0, 1]$. Let $\mathcal{P}_{p, R}$ denote the class of all probability distributions $P$ supported on the $\ell_p$-ball $B_p(R) = \{x \in \mathbb{R}^d : \|x\|_p \le R\}$, with target mean $\theta(P) = \mathbb{E}_P[X] \in \mathbb{R}^d$ under squared Euclidean loss $\|\hat{\theta} - \theta(P)\|_2^2$.

By Corollary 4 of Duchi, Jordan, and Wainwright (2018), there exist universal constants $0 < c \le C < \infty$ independent of $(d, n, R, \varepsilon, p)$ such that the **non-interactive** $\varepsilon$-LDP minimax risk obeys

$$
c\, R^2 \min\!\left(1,\; \max\!\left(\frac{1}{\sqrt{n \varepsilon^2}} \wedge \frac{d}{n \varepsilon^2},\; \frac{1}{(n \varepsilon^2)^{(2-p)/p}} \wedge \frac{d^{2(p-1)/p}}{n \varepsilon^2}\right)\right) \le \mathfrak{M}_n^{\mathrm{ni}}\bigl(\theta(\mathcal{P}_{p, R}), \|\cdot\|_2^2; \varepsilon\bigr) \le C\, R^2 \min\!\left(1,\; \frac{d}{n \varepsilon^2}\right).
$$

In particular:

1. **Euclidean ball ($p = 2$):** the upper and lower bounds match across all $(n, d, \varepsilon)$ at $\Theta(R^2 \min(1, d / (n \varepsilon^2)))$.
2. **General $p \in [1, 2]$ in the large-sample regime:** for $n \varepsilon^2 \gtrsim d^2$, both the lower and upper bounds simplify to $\Theta(R^2 d / (n \varepsilon^2))$ independent of $p \in [1, 2]$.

The lower bound follows from the non-interactive private Fano method (Proposition 2), while the upper bound is achieved by the non-interactive $\ell_p$-ball local randomizers of Duchi, Jordan, and Wainwright (2018, Section 4.2.3).

## Depends on

- [Locally differentially private Fano minimax lower bound](private-fano-minimax-lower-bound.md)
- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Non-interactive channels](non-interactive-channel.md)
- [Non-interactive locally private minimax risk](non-interactive-locally-private-minimax-risk.md)

## Proof depends on

- [Law of the private transcript](private-transcript-law.md)
- [Locally differentially private Fano minimax lower bound](private-fano-minimax-lower-bound.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 4.2.1 (Corollary 4) and Section 4.2.3.
