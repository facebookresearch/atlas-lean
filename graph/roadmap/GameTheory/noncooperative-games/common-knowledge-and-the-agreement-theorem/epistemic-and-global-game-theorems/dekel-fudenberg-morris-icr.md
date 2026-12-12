# Dekel-Fudenberg-Morris interim correlated rationalizability

Interim correlated rationalizability depends on a type only through its hierarchy of beliefs about payoff parameters, and it is exactly the set of actions that some type with that hierarchy plays in some Bayes-Nash equilibrium.

**Setting.** A finite Bayesian game form: finite players $I$, finite parameter set $\Theta$, finite actions $A_i$, payoffs $g_i:A\times\Theta\to\mathbb{R}$. For a type space $\mathcal{T}=(T_i,\pi_i)$, let $\hat\pi_i(t_i)$ be the hierarchy of beliefs about $\Theta$ induced by $t_i$, and $S_i^\infty[t_i]$ its [interim correlated rationalizable](interim-correlated-rationalizability.md) actions.

**Theorem (Dekel-Fudenberg-Morris 2007).**

- If $t_i$ and $t_i'$, possibly in different countable type spaces, satisfy $\hat\pi_i(t_i)=\hat\pi_i(t_i')$, then $S_i^\infty[t_i]=S_i^\infty[t_i']$.
- An action $a_i$ belongs to $S_i^\infty[t_i]$ if and only if there exist a type space $\mathcal{T}'$, a type $t_i'$ in it with $\hat\pi_i(t_i')=\hat\pi_i(t_i)$, and a Bayes-Nash equilibrium $\beta$ of $(\mathcal{T}',g)$ with

$$
\beta_i(t_i')(a_i)>0.
$$

## Depends on

- [Interim correlated rationalizability](interim-correlated-rationalizability.md)

## Proof depends on

None.

## Expansion

- Show by induction on $k$ that $S_i^k[t_i]$ is determined by the first $k$ levels of the hierarchy, since conjectures may correlate opponents' actions with $\theta$ freely.
- For the equilibrium characterization, build a type space whose types are pairs of an original type and a rationalizable action, with beliefs given by the supporting conjectures.
- The redundant types act as correlating devices, so the action component forms a Bayes-Nash equilibrium while hierarchies are preserved.

## Sources

- Dekel, E., Fudenberg, D., and Morris, S. (2007). Interim correlated rationalizability. Theoretical Economics 2. Working-paper version: [Interim Rationalizability (SSRN, 2005)](https://doi.org/10.2139/ssrn.676672)
