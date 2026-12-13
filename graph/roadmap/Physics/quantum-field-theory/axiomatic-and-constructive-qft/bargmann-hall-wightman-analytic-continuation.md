# Bargmann–Hall–Wightman analytic continuation theorem

Any Lorentz-invariant function holomorphic on the forward tube $\mathcal{T}_n$ extends uniquely to a single-valued function holomorphic on the extended tube $\mathcal{T}_n'$ that is invariant under the complex Lorentz group $L_+(\mathbb{C})$.

On complexified $d$-dimensional Minkowski space $\mathbb{C}^d$ ($d \ge 2$, standard case $d = 4$) with complexified bilinear form $z \cdot w = z^0 w^0 - \sum_{j=1}^{d-1} z^j w^j$, define the **forward tube**

$$
\mathcal{T}_n = \left\{ (\zeta_1, \dots, \zeta_n) \in (\mathbb{C}^d)^n : -\operatorname{Im} \zeta_j \in V_+ \text{ for } j = 1, \dots, n \right\},
$$

where $V_+ = \{y \in \mathbb{R}^d : y^0 > |\mathbf{y}|\}$ is the open forward light cone. Let $L_+(\mathbb{C}) = \mathrm{SO}(1, d-1; \mathbb{C})$ be the connected complex proper Lorentz group, and define the **extended tube**

$$
\mathcal{T}_n' = \bigcup_{\Lambda \in L_+(\mathbb{C})} \Lambda \mathcal{T}_n \subset (\mathbb{C}^d)^n.
$$

**Theorem (Bargmann–Hall–Wightman 1957).** Let $F : \mathcal{T}_n \to \mathbb{C}$ be holomorphic and invariant under the restricted real Lorentz group $L_+^\uparrow = \mathrm{SO}_0(1, d-1)$:

$$
F(\Lambda \zeta_1, \dots, \Lambda \zeta_n) = F(\zeta_1, \dots, \zeta_n) \qquad \text{for all } \Lambda \in L_+^\uparrow.
$$

Then $F$ admits a unique single-valued holomorphic extension to the extended tube $\mathcal{T}_n'$, and this extension is invariant under the full connected complex Lorentz group $L_+(\mathbb{C})$.

In particular, when $d$ is even (including $d = 4$), $-I \in L_+(\mathbb{C})$ lies in the connected component of the identity, so $F(-\zeta_1, \dots, -\zeta_n) = F(\zeta_1, \dots, \zeta_n)$ on $\mathcal{T}_n'$. Furthermore, $\mathcal{T}_n'$ contains real points—the **Jost points**, characterized by the convex hull of $\{\xi_1, \dots, \xi_n\}$ lying strictly in the spacelike region $\{x \in \mathbb{R}^d : x^2 < 0\}$—providing the analytic bridge to both PCT and spin–statistics.

## Depends on

- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)

## Proof depends on

- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)

## Sources

- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 2, §2.4, Theorem 2-11 and Theorem 2-12 (Bargmann–Hall–Wightman theorem and Jost points).
