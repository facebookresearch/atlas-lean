# Shelah–Spencer zero-one law for sparse random graphs

For the random graph in which each edge appears independently with probability n to the minus alpha, every first-order sentence has limiting probability 0 or 1 whenever alpha is irrational in the open unit interval, while for every rational alpha there the zero–one law fails.

**Theorem (Shelah and Spencer, 1988).** For $0 < \alpha < 1$ let $G(n, n^{-\alpha})$ be the random graph on vertex set $\{1, \dots, n\}$ in which each of the $\binom{n}{2}$ edges is present independently with probability $p(n) = n^{-\alpha}$. If $\alpha$ is irrational, then for every first-order sentence $\varphi$ in the language of graphs the limit $\lim_{n \to \infty} \Pr[G(n, n^{-\alpha}) \models \varphi]$ exists and equals $0$ or $1$. If $\alpha \in (0, 1)$ is rational, the zero–one law fails: there is a first-order sentence whose probabilities do not tend to $0$ or to $1$. (For instance at $\alpha = 1/2$ the probability of containing $K_5$, whose threshold is $n^{-1/2}$, tends to a limit strictly between $0$ and $1$; failure of the zero–one law is a different statement from nonexistence of the limit, which is not claimed here.)

## Expansion

For irrational $\alpha$ one shows that the almost-sure theory $T_\alpha$ is complete by analysing extension properties through the densities $v - \alpha e$ of nonempty small graphs with $v$ vertices and $e$ edges, and of proper extensions with $v$ new vertices and $e$ new edges, which for irrational $\alpha$ never vanish: the notions of safe and rigid extensions are defined through these densities, and an Ehrenfeucht–Fraïssé argument shows that any two models of $T_\alpha$ agree on every sentence. For rational $\alpha$ there is a strictly balanced graph $H$ whose density $v - \alpha e$ is exactly zero, and at its threshold the number of copies of $H$ converges to a Poisson distribution, so the probability that $H$ is present converges to a value strictly between $0$ and $1$.

Key unstated prerequisites needed before this node is ready for formalization:

- Densities of small graphs and threshold functions for strictly balanced subgraphs
- Safe and rigid extensions in sparse random graphs
- Ehrenfeucht–Fraïssé games for completeness of almost-sure theories

## Depends on

- [Zero-one law for first-order logic](../../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- S. Shelah and J. Spencer, "Zero-one laws for sparse random graphs", Journal of the American Mathematical Society 1(1) (1988), 97–115, [doi:10.1090/S0894-0347-1988-0924703-8](https://doi.org/10.1090/S0894-0347-1988-0924703-8) (Main Theorem and Section 1).
