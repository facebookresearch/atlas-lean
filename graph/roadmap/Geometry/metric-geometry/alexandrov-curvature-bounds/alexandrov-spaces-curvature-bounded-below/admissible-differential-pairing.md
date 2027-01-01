# Differential pairing for admissible scalar functions

Let $X$ be a nonempty finite-dimensional $\mathrm{CBB}(\kappa)$ Alexandrov space, where $\kappa\in\mathbb R$, and let $p\in U\subseteq X$ with $U$ open. Let $f,h:U\to\mathbb R$ be admissible scalar functions with chosen representations $(A_\alpha,\lambda_\alpha,\phi_\alpha)_{\alpha=1}^m$ and $(B_\beta,\mu_\beta,\psi_\beta)_{\beta=1}^{\ell}$, respectively. For each set $A$ in either representation, let $D_p(A)\subseteq\Sigma_pX$ consist of the initial directions of all minimizing geodesics from $p$ to points of $A$ at distance $d(p,A)$. Write $d_\Sigma$ for the angular metric on $\Sigma_pX$. For nonempty subsets $E,H\subseteq\Sigma_pX$, put $d_\Sigma(E,H)=\inf_{e\in E,\,w\in H}d_\Sigma(e,w)$, identifying a direction with its singleton in this notation.

Set $a_\alpha=\lambda_\alpha\phi_\alpha'(d(p,A_\alpha))$ and $b_\beta=\mu_\beta\psi_\beta'(d(p,B_\beta))$. The directional differential of $f$ on $\Sigma_pX$ is $d_pf(v)=-\sum_{\alpha=1}^m a_\alpha\cos d_\Sigma(v,D_p(A_\alpha))$, and the differential of $h$ is given by the corresponding formula with $b_\beta$ and $B_\beta$. The differential pairing associated with the chosen representations is

$$
P_p(f,h)=\sum_{\alpha=1}^m\sum_{\beta=1}^{\ell}a_\alpha b_\beta\cos d_\Sigma(D_p(A_\alpha),D_p(B_\beta)).
$$

The pairing depends on the chosen representations, not just on the values of the functions.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Space of directions as a metric completion](completed-space-of-directions.md)
- [Metric tangent cone at a point](metric-tangent-cone.md)
- [Admissible scalar functions on Alexandrov spaces](admissible-distance-function.md)

## Proof depends on

None.

## Sources

- V. Kapovitch, "Perelman's stability theorem", Surveys in Differential Geometry XI (2007), 103–136, doi:10.4310/SDG.2006.v11.n1.a5, §5, first-variation formula after Definition 5.1 and pairing following (5.1).
