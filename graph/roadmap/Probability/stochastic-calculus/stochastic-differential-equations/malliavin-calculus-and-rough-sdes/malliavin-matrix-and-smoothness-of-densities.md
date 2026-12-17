# Malliavin nondegeneracy and smoothness of densities (Hörmander criterion)

If an $\mathbb{R}^n$-valued Wiener functional $F \in \mathbb{D}^{\infty}(\mathbb{R}^n)$ has an invertible Malliavin covariance matrix $\gamma_F$ with $(\det \gamma_F)^{-1} \in \bigcap_{p \ge 1} L^p(\Omega)$, then the law of $F$ admits a $C^\infty$ density.

Let $F = (F^1, \dots, F^n)$ be a random vector with components in $\mathbb{D}^\infty = \bigcap_{k \ge 1, p \ge 1} \mathbb{D}^{k,p}$, and define its **Malliavin covariance matrix** $\gamma_F = (\langle DF^i, DF^j \rangle_H)_{1 \le i, j \le n}$. Suppose $F$ is **nondegenerate** in the sense of Malliavin: $\gamma_F$ is almost surely invertible and

$$
(\det \gamma_F)^{-1} \in \bigcap_{1 \le p < \infty} L^p(\Omega).
$$

Then the law of $F$ on $\mathbb{R}^n$ is absolutely continuous with respect to Lebesgue measure and admits a bounded infinitely differentiable density $p_F \in C_b^\infty(\mathbb{R}^n)$ (in fact in the Schwartz space $\mathcal{S}(\mathbb{R}^n)$). Applied to the solution $X_t$ of a Stratonovich SDE $dX_t = V_0(X_t)\,dt + \sum_{j=1}^m V_j(X_t) \circ dB_t^j$ with $V_0, V_1, \dots, V_m \in C_b^\infty(\mathbb{R}^n, \mathbb{R}^n)$ satisfying Hörmander's bracket-generating condition at $x_0$ (that $V_1, \dots, V_m$ together with all iterated Lie brackets formed from $V_0, V_1, \dots, V_m$, excluding $V_0$ itself, span $\mathbb{R}^n$ at $x_0$), this yields smoothness of the transition density $p_t(x_0, y)$ for all $t > 0$.

## Depends on

- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Skorokhod divergence operator and Malliavin integration by parts](skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Skorokhod divergence operator and Malliavin integration by parts](skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [Stratonovich chain rule for $C^3$ functions of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-chain-rule.md)

## Expansion

Break the theorem into four self-contained milestones following Nualart Chapter 2:
1. **Iterated integration by parts:** construct weights $H_\alpha(F, G) \in \mathbb{D}^\infty$ for each multi-index $\alpha$ shifting $\partial^\alpha \varphi(F)$ onto $G$ against all $\varphi \in C_b^\infty(\mathbb{R}^n)$.
2. **Meyer's equivalence of norms / $L^p$ continuity of $\delta$:** bound $\|\delta(u)\|_{k,p}$ by $\|u\|_{k+1,p}$ to control iterated Skorokhod divergences.
3. **Fourier decay criterion:** deduce rapid decay of $\mathbb{E}[e^{i \xi \cdot F}]$ as $|\xi| \to \infty$ from the iterated integration-by-parts bounds, yielding $p_F \in \mathcal{S}(\mathbb{R}^n)$.
4. **Norris's lemma and Hörmander's bracket condition:** verify $(\det \gamma_{X_t})^{-1} \in L^p$ for hypoelliptic Stratonovich SDEs via the stochastic flow Jacobian.

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28329-3), Chapter 2, Section 2.1, Theorem 2.1.4 and Section 2.3, Theorem 2.3.2.
- P. Malliavin, *Stochastic calculus of variation and hypoelliptic operators*, Proc. Internat. Symp. SDE Kyoto (1978), 195–263.
- J. Norris, *Simplified Malliavin calculus*, Séminaire de Probabilités XX, Lecture Notes in Math. 1204, Springer (1986), 101–130, [Springer](https://link.springer.com/chapter/10.1007/BFb0075716).
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Definition 9.4, Theorem 9.6 and Theorem 10.8.
