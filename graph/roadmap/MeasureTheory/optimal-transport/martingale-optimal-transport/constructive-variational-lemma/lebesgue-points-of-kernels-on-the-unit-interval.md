# Lebesgue points of kernels on the unit interval

Call an interval of the form $]q, q']$ or $]-\infty, q']$ with $q, q' \in \mathbb Q \cup \{\pm\infty\}$ a *rational semiopen interval*. Let $\pi$ be a probability measure on $\mathbb R^2$ whose first marginal is Lebesgue measure $\lambda$ on $[0, 1]$, with a disintegration $(\pi_t)_{t \in [0, 1]}$. There is a set $R \subseteq [0, 1]$ with $\lambda(R) = 1$ such that for every $s \in R$, every rational semiopen interval $B$, and all sequences $a_n, b_n \to s$ with $a_n \le s < b_n$ or $a_n < s \le b_n$,

$$\lim_{n \to \infty} \frac{1}{b_n - a_n} \int_{a_n}^{b_n} |\pi_t(B) - \pi_s(B)|\,dt = 0 .$$

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)

## Proof

There are countably many rational semiopen intervals $B$ and rational numbers $r$. For each pair, the function $f_{B,r}(t) = |\pi_t(B) - r|$ is bounded and measurable on $[0, 1]$, and Lebesgue measure on $\mathbb R$ is doubling, so the Lebesgue differentiation theorem (with $K = 1$, centers $w_n = s$ and radii $\varepsilon_n \to 0$) gives a full-measure set on which

$$\frac{1}{2\varepsilon} \int_{s - \varepsilon}^{s + \varepsilon} f_{B,r} \to f_{B,r}(s),$$

the integrand extended by $0$ outside $[0, 1]$ and $s$ restricted to the open interval. Let $R$ be the intersection of these countably many sets. For $s \in R$, $B$ fixed and $\delta > 0$, choose rational $r$ with $|r - \pi_s(B)| < \delta$; then $|\pi_t(B) - \pi_s(B)| \le f_{B,r}(t) + \delta$, so

$$\limsup_{\varepsilon \to 0} \frac{1}{2\varepsilon} \int_{s - \varepsilon}^{s + \varepsilon} |\pi_t(B) - \pi_s(B)|\,dt \le f_{B,r}(s) + \delta < 2\delta .$$

For the sequences in the statement, put $\varepsilon_n = \max(s - a_n, b_n - s)$; then $b_n - a_n \ge \varepsilon_n$ and $[a_n, b_n] \subseteq [s - \varepsilon_n, s + \varepsilon_n]$, so the average over $[a_n, b_n]$ is at most twice the symmetric average over $[s - \varepsilon_n, s + \varepsilon_n]$, which tends to $0$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the density relations (36)–(38) and Lemma B.1.
