# Large discrepancy gives large nearly monochromatic rectangles

A $\pm 1$ function of discrepancy $\delta$ has, under every distribution and for every $\varepsilon \le 1/2$, a rectangle of measure $2^{-O(\delta^{-1} \log(1/\varepsilon))}$ on which its average has absolute value at least $1 - \varepsilon$.

Let $X$ and $Y$ be finite nonempty sets and $f : X \times Y \to \{-1, 1\}$. A *rectangle* is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. The *rank* of $f$ is the rank over $\mathbb{R}$ of its $X \times Y$ matrix of values $\pm 1$. For a probability distribution $\mu$ on $X \times Y$ and a rectangle $R$ with $\mu(R) > 0$, $\mathbb{E}_\mu[f \mid R]$ is the average of $f$ under $\mu$ conditioned on $R$. The discrepancy $\mathrm{disc}(f)$ is as on the page on [the discrepancy of low-rank sign matrices](low-rank-sign-matrices-have-large-discrepancy.md).

**Theorem (Lovett).** There is an absolute constant $C > 0$ with the following property. Let $f : X \times Y \to \{-1, 1\}$ have $\mathrm{disc}(f) = \delta$. Then for every $\varepsilon \in (0, 1/2]$ and every probability distribution $\mu$ on $X \times Y$, there is a rectangle $R$ with

$$
\mu(R) \ge 2^{-C \delta^{-1} \log(1/\varepsilon)} \qquad\text{and}\qquad \big|\mathbb{E}_\mu[f \mid R]\big| \ge 1 - \varepsilon ,
$$

and if $\mathbb{E}_\mu[f] \ge 0$, then $R$ can be chosen with $\mathbb{E}_\mu[f \mid R] \ge 1 - \varepsilon$.

## Depends on

- [Low-rank sign matrices have large discrepancy](low-rank-sign-matrices-have-large-discrepancy.md)

## Proof depends on

- [Yao's minimax principle](../../../randomized-and-quantum-complexity/yao-s-minimax-principle/yao-minimax.md)

## Sources

- S. Lovett, "Communication is bounded by root of rank", *Journal of the ACM* 63(1):1:1–1:9, 2016, [https://doi.org/10.1145/2724704](https://doi.org/10.1145/2724704); read in arXiv:1306.1877v2, whose numbering is used here: Section 3, Lemma 3.1 with its proof (due to Vadhan, through the minimax principle), and Lemma 1.2, its case of the uniform distribution. The lemma as printed concludes $\mathbb{E}_\mu[f \mid R] \ge 1 - \varepsilon$ for every $\varepsilon > 0$; the statement above is what the proof establishes, since it assumes "without loss of generality that $\mathbb{E}_\mu[f] \ge 0$, otherwise apply the lemma to $-f$" and chooses $t$ with $q^t/p^t \le \varepsilon/2$, ending with $\mu(R^*) \ge p^t/4$.
