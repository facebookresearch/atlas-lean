# Symmetric first-price auction equilibrium

**Theorem.** In the symmetric independent private values model with $n \ge 2$ bidders and value distribution $F_V$ with continuous positive density on $[\underline{v}, \overline{v}]$, consider the first-price sealed-bid auction without reserve price. The strategy

$$
\beta(v) = v - \frac{\int_{\underline{v}}^{v} F_V(s)^{n-1}\,\mathrm{d}s}{F_V(v)^{n-1}} \quad (\underline{v} \lt v \le \overline{v}), \qquad \beta(\underline{v}) = \underline{v},
$$

is continuous and strictly increasing on $[\underline{v}, \overline{v}]$ and continuously differentiable on $(\underline{v}, \overline{v}]$, and the profile in which every bidder bids $\beta(V_i)$ is a symmetric Bayesian Nash equilibrium. It is the only symmetric equilibrium in strategies that are continuous on the closed support, strictly increasing and differentiable on $(\underline{v}, \overline{v}]$.

## Depends on

- [Standard auction econometric model](../../../Economics/econometric-theory/structural-auction-identification/standard-auction-econometric-model.md)

## Proof depends on

None.

## Expansion

- **Necessary condition.** If all rivals use a strictly increasing differentiable strategy $\beta$, a bidder with value $v$ who bids $\beta(w)$ wins with probability $F_V(w)^{n-1}$ and gets expected payoff $(v - \beta(w))F_V(w)^{n-1}$. The first-order condition at $w = v$ gives the linear differential equation $\frac{\mathrm{d}}{\mathrm{d}v}\big(\beta(v)F_V(v)^{n-1}\big) = v\,\frac{\mathrm{d}}{\mathrm{d}v}F_V(v)^{n-1}$.
- **Boundary condition and solution.** Write $H(v) = F_V(v)^{n-1}$. Since $H(\underline{v}) = 0$ and equilibrium bids are bounded near $\underline{v}$, $\beta(v)H(v) \to 0$ as $v \downarrow \underline{v}$, so integrating the differential equation gives $\beta(v)H(v) = \int_{\underline{v}}^{v} s\,\mathrm{d}H(s)$; integration by parts turns this into the displayed formula, which is therefore the only candidate.
- **Sufficiency.** For the displayed $\beta$, the expected payoff from bidding $\beta(w)$ with value $v$ is $vH(w) - \beta(w)H(w) = \int_{\underline{v}}^{w}(v - s)\,\mathrm{d}H(s)$, whose derivative in $w$ is $(v - w)H'(w)$, of the sign of $v - w$ for $w$ in the interior $(\underline{v}, \overline{v})$, where $H'(w) \gt 0$ (at $\underline{v}$ it can vanish); so $w = v$ is optimal, and bids above $\beta(\overline{v})$ or below $\underline{v}$ do no better than bidding $\beta(\overline{v})$ or $\underline{v}$.
- **Monotonicity and smoothness.** Show $\beta(v) \lt v$ for $v \gt \underline{v}$ and $\beta'(v) = (n-1)\,f_V(v)\,(v - \beta(v))/F_V(v) \gt 0$ on $(\underline{v}, \overline{v}]$, and $\beta(v) \to \underline{v}$ as $v \downarrow \underline{v}$.

## Sources

- John G. Riley and William F. Samuelson, "Optimal Auctions", *The American Economic Review* 71(3):381–392, 1981.
- Paul R. Milgrom and Robert J. Weber, "A Theory of Auctions and Competitive Bidding", *Econometrica* 50(5):1089–1122, 1982, [doi:10.2307/1911865](https://doi.org/10.2307/1911865).
