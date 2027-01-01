# Harsanyi's purification theorem

Let $G$ be a finite game in strategic form with finite player set $N$, nonempty finite pure strategy sets $S_i$ and payoffs $G_i$, and let $G^{\varepsilon}$, $\varepsilon\gt 0$, be the disturbed games for fixed independent disturbances $\theta_1,\dots,\theta_n$ with values in $[-1,1]^S$ and absolutely continuous distributions with continuously differentiable densities. A Bayesian equilibrium of $G^{\varepsilon}$ is an equilibrium in distributional strategies of $G^{\varepsilon}$. A pure strategy profile $b=(b_1,\dots,b_n)$ of $G^{\varepsilon}$ induces the mixed strategy profile $\sigma(b)$ of $G$ with $\sigma(b)_i(s_i)=\Pr(b_i(\theta_i)=s_i)$. A mixed Nash equilibrium $\sigma$ of $G$ is quasi-strong if every best reply of every player $i$ to $\sigma_{-i}$ assigns probability zero to every pure strategy outside the support of $\sigma_i$.

1. **Essential purity.** For every $\varepsilon\gt 0$, every Bayesian equilibrium of $G^{\varepsilon}$ is in pure strategies: for each player $i$ the distributional strategy of $i$ assigns probability one to the graph of a Borel measurable map $b_i\colon[-1,1]^S\to S_i$, so that almost every type of player $i$ chooses a pure strategy of $G$, and this choice is almost surely its unique best reply.
2. **Existence.** For every $\varepsilon\gt 0$, $G^{\varepsilon}$ has a Bayesian equilibrium in pure strategies.
3. **Purification.** There is a closed set $\mathcal{N}\subseteq\mathbb{R}^{N\times S}$ of Lebesgue measure zero, which may depend on the distributions of $\theta_1,\dots,\theta_n$, with the following property. If the payoff vector of $G$ lies outside $\mathcal{N}$ and $\sigma$ is a quasi-strong mixed Nash equilibrium of $G$, then there are $\bar\varepsilon\gt 0$ and, for every $\varepsilon\in(0,\bar\varepsilon)$, a Bayesian equilibrium $b^{\varepsilon}$ of $G^{\varepsilon}$ in pure strategies such that $\sigma(b^{\varepsilon})\to\sigma$ as $\varepsilon\to 0$; that is, for every player $i$ and every $s_i\in S_i$,

    $$
    \lim_{\varepsilon\to 0}\Pr\big(b^{\varepsilon}_i(\theta_i)=s_i\big)=\sigma_i(s_i).
    $$

## Depends on

- [Harsanyi's disturbed game](disturbed-game.md)
- [Equilibrium in distributional strategies](../bayesian-type-spaces-and-global-games/equilibrium-in-distributional-strategies.md)
- [Mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

- Essential purity: for fixed strategies of the others, the set of types at which two pure strategies of player $i$ give equal disturbed payoffs is contained in a hyperplane of $\mathbb{R}^S$, which is null for an absolutely continuous distribution.
- Existence: map each mixed profile of $G$ to the profile induced by the almost surely unique best replies of the types, and apply a fixed-point theorem on the compact convex set of mixed profiles of $G$.
- Purification: near ties between strategies in the support of $\sigma_i$ the choice probabilities need not extend continuously in the opponents' profile and $\varepsilon$ at $\varepsilon=0$, so write the differences of the expected payoffs of these strategies as $\varepsilon$ times new unknowns. In the induced mixed profile and these rescaled differences, the equilibrium conditions of $G^{\varepsilon}$ depend smoothly on $\varepsilon$, using the continuously differentiable densities. At $\varepsilon=0$ they are solved by $\sigma$ together with rescaled differences for which the choice probabilities are those of $\sigma$, and for payoff vectors outside a closed null set the relevant Jacobian is nonsingular at every quasi-strong equilibrium, so the implicit function theorem gives a continuous branch of solutions for small $\varepsilon$.

## Sources

- John C. Harsanyi, "Games with randomly disturbed payoffs: A new rationale for mixed-strategy equilibrium points", *International Journal of Game Theory* 2(1):1–23, 1973, [doi:10.1007/bf01737554](https://doi.org/10.1007/bf01737554): quasi-strong equilibria, Section 2, p. 4; Theorem 1 and its Corollary, p. 9, and Theorem 2, p. 10 (item 1); Theorem 4, p. 10 (item 2); Theorem 7, p. 20, with the definition of "almost all games" on p. 19 (item 3).
