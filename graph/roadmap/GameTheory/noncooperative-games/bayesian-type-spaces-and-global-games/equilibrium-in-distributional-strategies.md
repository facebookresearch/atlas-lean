# Equilibrium in distributional strategies

Let a Bayesian game with a common prior $\eta$ on $T=T_0\times T_1\times\cdots\times T_n$, action sets $A_i$ and payoffs $u_i$ be given. A distributional strategy of player $i$ is a Borel probability measure $\mu_i$ on $T_i\times A_i$ whose marginal on $T_i$ is $\eta_i$. Writing $\mu_i(\cdot\mid t_i)$ for a regular conditional distribution of the action given the type, a profile $\mu=(\mu_1,\dots,\mu_n)$ gives player $i$ the expected payoff

$$
U_i(\mu)=\int_T\int_A u_i(a,t)\mathrm{d}\big(\mu_1(\cdot\mid t_1)\otimes\cdots\otimes\mu_n(\cdot\mid t_n)\big)(a)\mathrm{d}\eta(t).
$$

A profile $\mu$ is an equilibrium in distributional strategies if $U_i(\mu)\ge U_i(\mu_i',\mu_{-i})$ for every player $i$ and every distributional strategy $\mu_i'$ of $i$. A pure strategy $\alpha_i\colon T_i\to A_i$ is identified with the distributional strategy that assigns probability one to its graph, $\mu_i(B)=\eta_i\lbrace t_i : (t_i,\alpha_i(t_i))\in B\rbrace$; an equilibrium in pure strategies is an equilibrium in distributional strategies all of whose entries are of this form.

## Depends on

- [Bayesian game with a common prior](bayesian-game.md)

## Sources

- Paul R. Milgrom and Robert J. Weber, "Distributional Strategies for Games with Incomplete Information", *Mathematics of Operations Research* 10(4):619–632, 1985, [doi:10.1287/moor.10.4.619](https://doi.org/10.1287/moor.10.4.619), Section 3, p. 624 (definition of a distributional strategy and of its expected payoff).
