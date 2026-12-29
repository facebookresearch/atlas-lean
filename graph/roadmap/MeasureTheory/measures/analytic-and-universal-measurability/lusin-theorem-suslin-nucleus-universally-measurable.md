# Lusin's theorem for Suslin schemes of universally measurable sets

Let $X$ be a Polish space and let $\mathcal U_X$ be its [universal σ-algebra](universal-sigma-algebra.md). If $S$ is a [Suslin scheme](suslin-scheme-and-nucleus.md) for $\mathcal U_X$, then its nucleus $N(S)$ belongs to $\mathcal U_X$; that is, $\mathcal S(\mathcal U_X) = \mathcal U_X$.

## Depends on

- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Suslin schemes and their nuclei](suslin-scheme-and-nucleus.md)

## Proof depends on

- [Outer measure continuity and completion for a Borel probability measure](outer-measure-continuity-and-completion.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Expansion

- Define for each $(\sigma_1, \dots, \sigma_k) \in \Sigma$ the set $M(\sigma_1, \dots, \sigma_k) = \{(\zeta_1, \zeta_2, \dots) \in \mathcal N : \zeta_1 \le \sigma_1, \dots, \zeta_k \le \sigma_k\}$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (89), p. 167).
- Define for each $(\sigma_1, \dots, \sigma_k) \in \Sigma$ the set $R(\sigma_1, \dots, \sigma_k) = \bigcup_{z \in M(\sigma_1, \dots, \sigma_k)} \bigcap_{s < z} S(s)$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (90), p. 167).
- Define for each $(\sigma_1, \dots, \sigma_k) \in \Sigma$ the set $K(\sigma_1, \dots, \sigma_k) = \bigcup_{\tau_1 \le \sigma_1, \dots, \tau_k \le \sigma_k} \bigcap_{j=1}^k S(\tau_1, \dots, \tau_j)$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (92), p. 167).
- Prove that $R(\sigma_1, \dots, \sigma_k) \subseteq K(\sigma_1, \dots, \sigma_k)$ for every $(\sigma_1, \dots, \sigma_k) \in \Sigma$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (91), p. 167).
- Prove that $K(\sigma_1, \dots, \sigma_k) \in \mathcal U_X$ for every $(\sigma_1, \dots, \sigma_k) \in \Sigma$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, p. 168).
- Prove that for every Borel probability measure $p$ on $X$ and every $\varepsilon > 0$, there exists a sequence $(\bar\zeta_1, \bar\zeta_2, \dots) \in \mathcal N$ such that $p^*(A) \le p^*(R(\bar\zeta_1, \dots, \bar\zeta_k)) + \varepsilon$ for every $k \ge 1$, where $A = N(S)$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (93), p. 168).
- Prove that for every $k \ge 1$, $1 \ge p^*(A) - \varepsilon + p(X \setminus K(\bar\zeta_1, \dots, \bar\zeta_k))$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equation (94), p. 168).
- Prove that $\bigcap_{k=1}^{\infty} K(\zeta_1, \dots, \zeta_k) \subseteq A$ for every $(\zeta_1, \zeta_2, \dots) \in \mathcal N$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, Equations (95)–(97), pp. 168–169).
- Prove that $p^*(A) + p^*(X \setminus A) \le 1$ for every Borel probability measure $p$ on $X$ (Bertsekas and Shreve, 1978, Section 7.6.2, proof of Proposition 7.42, p. 169).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.2, Proposition 7.42 (Lusin's theorem) and its proof, Equations (88)–(97), pp. 167–169.
