# Weinstein-Yildiz structure theorem for rationalizable predictions

With rich payoff uncertainty, every rationalizable action of a type is the unique rationalizable action of some nearby type, so no strict refinement of rationalizability yields predictions robust to small changes in higher-order beliefs.

**Setting.** Finite players $I$, finite action sets $A_i$, a finite parameter set $\Theta$ and payoffs $g_i:A\times\Theta\to\mathbb{R}$ satisfying richness: for each $i$ and $a_i\in A_i$ there is $\theta^{a_i}\in\Theta$ at which $a_i$ is strictly dominant for $i$. Types are points of the universal type space $T_i^*$ over $\Theta$ with the product topology, and $S_i^\infty[t_i]$ denotes [interim correlated rationalizability](interim-correlated-rationalizability.md), which depends only on the hierarchy.

**Theorem (Weinstein-Yildiz 2007).** For every $t_i\in T_i^*$, every $a_i\in S_i^\infty[t_i]$ and every product-topology neighborhood $U$ of $t_i$, there is $t_i'\in U$ with

$$
S_i^\infty[t_i']=\{a_i\}.
$$

Consequently, if $\Sigma_i$ is any solution concept with $\emptyset\ne\Sigma_i[t]\subseteq S_i^\infty[t]$ for all types, every $a_i\in S_i^\infty[t_i]$ is the unique $\Sigma_i$-prediction at types arbitrarily close to $t_i$.

## Depends on

- [Interim correlated rationalizability](interim-correlated-rationalizability.md)

## Proof depends on

- [Dekel-Fudenberg-Morris interim correlated rationalizability](dekel-fudenberg-morris-icr.md)

## Expansion

- Finite types are dense in the product topology, so approximate $t_i$ by a finite type preserving rationalizability of $a_i$ up to a high order $k$.
- Perturb high-order beliefs slightly toward dominance states $\theta^{a_j}$, creating a contagion chain in which each type's unique best reply is the targeted action.
- Because the perturbation is at orders above $k$, the resulting type lies in $U$, and its unique rationalizable action is $a_i$; the corollary follows from $\Sigma_i\subseteq S_i^\infty$.

## Sources

- Weinstein, J., and Yildiz, M. (2007). A structure theorem for rationalizability with application to robust predictions of refinements. Econometrica 75, 365-400. [doi:10.1111/j.1468-0262.2006.00751.x](https://doi.org/10.1111/j.1468-0262.2006.00751.x)
