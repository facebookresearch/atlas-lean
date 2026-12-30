# Randomized nomination rules and symmetrization

Let $N$ be a finite set of agents with $n = |N| \ge 2$, and let $N^N_-$ be the set of [nomination profiles](nomination-profile.md), with [scores](nomination-score.md) $s_i(x)$. Let $\Delta(N) = \{\delta \in \mathbb{R}^N : \delta_i \ge 0 \text{ for all } i,\ \sum_{i \in N} \delta_i = 1\}$ be the set of lotteries over $N$. A *randomized nomination rule* is a function $\varphi : N^N_- \to \Delta(N)$; agent $i$ wins at $x$ with probability $\varphi_i(x)$. A nomination rule $\phi$ is identified with the randomized rule that puts probability $1$ on $\phi(x)$.

- *Impartiality:* for all $i \in N$, all $x_{-i}$ and all $y_i, y'_i \in N \setminus \{i\}$, $\varphi_i(y_i, x_{-i}) = \varphi_i(y'_i, x_{-i})$.
- *Negative unanimity:* for all $x \in N^N_-$ and $i \in N$, $s_i(x) = 0$ implies $\varphi_i(x) = 0$.
- *Symmetry:* a permutation $\sigma$ of $N$ renames a profile $x$ to $x^\sigma$, given by $(x^\sigma)_k = \sigma(x_{\sigma^{-1}(k)})$, so that $\sigma(i)$ nominates $\sigma(j)$ in $x^\sigma$ exactly when $i$ nominates $j$ in $x$; $\varphi$ is symmetric if $\varphi_{\sigma(i)}(x^\sigma) = \varphi_i(x)$ for all permutations $\sigma$, all $x$ and all $i$.

The *symmetrization* of $\varphi$ is the randomized nomination rule

$$\varphi^{\mathrm{sym}}_i(x) = \frac{1}{n!} \sum_{\sigma} \varphi_{\sigma(i)}(x^\sigma),$$

the sum running over all permutations $\sigma$ of $N$.

## Depends on

- [Nomination profiles](nomination-profile.md)
- [Nomination rules](nomination-rule.md)
- [Nomination scores](nomination-score.md)
- [Changing one nomination](ballot-update.md)

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>. Section 4, p. 188: Definition 4, the randomized forms of impartiality and negative unanimity, the renaming action, symmetry, and the symmetrization on p. 189.
