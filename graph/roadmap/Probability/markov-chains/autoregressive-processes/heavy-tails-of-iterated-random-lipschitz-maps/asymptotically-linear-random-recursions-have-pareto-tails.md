
# Asymptotically linear random recursions have Pareto tails

Let $\theta_1, \theta_2, \dots$ be independent with law $\mu$ on a metric space $\Theta$, and let $\psi \colon \mathbb R^d \times \Theta \to \mathbb R^d$ be jointly measurable, with each $\psi_\theta = \psi(\cdot, \theta)$ Lipschitz with constant $L_\theta$. Assume $\int \log L_\theta\, d\mu < 0$ and

$$\int \bigl(|\log L_\theta| + \log^+ |\psi_\theta(x_0)|\bigr)\, d\mu < \infty$$

for some $x_0$, and let $\nu$ be a stationary probability law of the recursion $X_n = \psi_{\theta_n}(X_{n-1})$; let $S$ have law $\nu$. Write $\psi_{\theta, t}(x) = t\, \psi_\theta(t^{-1} x)$ for $t > 0$. Assume:

- (H1) for every $\theta$ there is a map $\bar\psi_\theta$ with $\psi_{\theta, t}(x) \to \bar\psi_\theta(x)$ as $t \to 0$ for every $x$, and $\bar\psi_\theta(x) = M_\theta x$ for every $x \in \operatorname{supp} \nu$, where $M_\theta$ takes values in $G = \mathbb R^*_+ \times K$ for a closed subgroup $K$ of the orthogonal group;
- (H2) for every $\theta$ there is $N_\theta$ with $|\psi_\theta(x) - M_\theta x| \le |N_\theta|$ for every $x \in \operatorname{supp} \nu$;
- (H3) $G$ is the smallest closed semigroup containing the support of the law of $M$;
- (H4) the conditional law of $\log |M|$ given $M \ne 0$ is non-arithmetic;
- (H5) $\mathbb E |M|^\alpha = 1$ for some $\alpha \in (0, s_\infty)$, where $s_\infty = \sup\{s : \mathbb E |M|^s < \infty\}$;
- (H6) $\mathbb E\bigl(|M|^\alpha\, |\log |M||\bigr) < \infty$;
- (H7) $\mathbb E |N|^\alpha < \infty$.

Then $\nu$ is the only stationary probability law of the recursion and, with $m_\alpha = \mathbb E\bigl(|M|^\alpha \log |M|\bigr)$,

$$\lim_{t \to \infty} t^\alpha\, \mathbb P(|S| > t) = \frac{1}{\alpha\, m_\alpha}\, \mathbb E\bigl(|\psi(S)|^\alpha - |M S|^\alpha\bigr),$$

where $\psi = \psi_\theta$ and $M = M_\theta$ for $\theta \sim \mu$ independent of $S$; here $m_\alpha > 0$, as the source notes right after (1.10).

## Expansion

Statement prerequisites:

None: the statement is about a random recursion; it uses no other page of the graph.

Proof prerequisites:

The proof is not yet broken down into graph pages; it needs:

- the reduction of the source's Section 4 to renewal theory on the group $G$, following its reference [5] for affine recursions (proof obligation);
- the identification of the limit constant (proof obligation).

## Sources
- M. Mirek, "Heavy tail phenomenon and convergence to stable laws for iterated Lipschitz maps", *Probability Theory and Related Fields* 151(3–4):705–734, 2011, <https://doi.org/10.1007/s00440-010-0312-9> (version read: the published article, open access at the publisher): Section 1.1, the setting (1.1), Assumptions 1.6 (H1)–(H2) and 1.7 (H3)–(H7), and Theorem 1.8, equation (1.10).
