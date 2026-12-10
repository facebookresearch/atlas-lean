# Spherical local maxima of the absolute kurtosis contrast

On the unit sphere $S^{d-1}$ of whitened demixing directions, the local maximizers of the absolute kurtosis objective $|\kappa_4(w^{\mathsf{T}} Z)|$ are precisely the signed columns $\pm q_j$ of the orthogonal mixing matrix $Q$ corresponding to sources with nonzero excess kurtosis.

**Theorem (Delfosse–Loubaton 1995).** Let $Z = Q S$ be a whitened $d$-channel linear ICA mixture ($d \ge 2$, $Q = [q_1, \dots, q_d] \in O(d)$) where $S_1, \dots, S_d$ are mutually independent zero-mean unit-variance random variables with finite fourth moments and excess kurtoses $\kappa_j = \kappa_4(S_j)$. Assume that at least one $\kappa_j \ne 0$. Define the spherical contrast $J : S^{d-1} \to [0, \infty)$ by

$$
J(w) = \bigl|\kappa_4(w^{\mathsf{T}} Z)\bigr| = \bigl|\mathbb{E}\bigl[(w^{\mathsf{T}} Z)^4\bigr] - 3\bigr|.
$$

Then a unit vector $w \in S^{d-1}$ is a local maximizer of $J$ on $S^{d-1}$ if and only if $w = \pm q_j$ for some index $j \in \{1, \dots, d\}$ with $\kappa_j \ne 0$. Moreover, every such $\pm q_j$ is a strict local maximizer of $J$ on $S^{d-1}$, with value $J(\pm q_j) = |\kappa_j|$.

**Proof sketch.** Set $u = Q^{\mathsf{T}} w \in S^{d-1}$ and $F(u) = \sum_{j=1}^d \kappa_j u_j^4$. If $u = \pm e_k$ with $\kappa_k \ne 0$, writing $u_k^2 = 1 - r^2$ where $r^2 = \sum_{j \ne k} u_j^2$ gives $F(u) = \kappa_k(1 - 2r^2 + r^4) + O(r^4)$, so $|F(u)| = |\kappa_k|(1 - 2r^2) + O(r^4) < |\kappa_k|$ for all sufficiently small $r > 0$, proving $\pm q_k$ is a strict local maximizer. Conversely, suppose $u \in S^{d-1}$ is a local maximizer of $|F|$. Since $\kappa_j \ne 0$ for at least one $j$, the nonzero polynomial $F$ cannot vanish on any nonempty open subset of $S^{d-1}$, so $F(u) = 0$ cannot be a local maximum of $|F|$. Assume $F(u) > 0$ (the case $F(u) < 0$ is symmetric by negating all $\kappa_j$). If $u$ had two nonzero coordinates $u_a, u_b \ne 0$ with $u_a^2 + u_b^2 = r^2 > 0$, restricting $F$ to the circle slice $t = u_a^2 \in (0, r^2)$ gives $h(t) = \kappa_a t^2 + \kappa_b (r^2 - t)^2 + C$, whose interior local maximum requires $h'(t) = 2(\kappa_a + \kappa_b)t - 2\kappa_b r^2 = 0$ and $h''(t) = 2(\kappa_a + \kappa_b) \le 0$. If $\kappa_a + \kappa_b = 0$ then $\kappa_a = \kappa_b = 0$, impossible if some $\kappa_c > 0$ with $u_c \ne 0$ (transferring mass from $u_a$ to $u_c$ strictly increases $F$); otherwise $\kappa_a + \kappa_b < 0$ forces both $\kappa_a < 0$ and $\kappa_b < 0$. Applying this to every pair in $\operatorname{supp}(u)$ forces $\kappa_j < 0$ for all $j \in \operatorname{supp}(u)$, contradicting $F(u) > 0$. Thus $u$ has a single nonzero entry $u = \pm e_k$ with $\kappa_k \ne 0$.

## Depends on

- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Proof depends on

- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Sources

- N. Delfosse and P. Loubaton, "Adaptive blind separation of independent sources: A deflation approach", *Signal Processing* 45(1) (1995), 59–83, Proposition 1 and Section 3, [doi:10.1016/0165-1684(95)00042-C](https://doi.org/10.1016/0165-1684(95)00042-C).
- A. Hyvärinen, "Fast and robust fixed-point algorithms for independent component analysis", *IEEE Transactions on Neural Networks* 10(3) (1999), 626–634, Theorem 1 (with $G(u) = u^4$) and following remark, [doi:10.1109/72.761722](https://doi.org/10.1109/72.761722).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 8.2.2, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
