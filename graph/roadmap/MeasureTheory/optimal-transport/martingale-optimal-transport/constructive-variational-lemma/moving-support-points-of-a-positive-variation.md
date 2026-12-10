# Moving support points of a positive variation

Let $c$ be continuous and $\tau$ a finitely supported positive [variation](variations-of-martingale-transport-plans.md) with $\operatorname{spt}(\tau^+) = \{p_1, \dots, p_d\}$. There is $\varepsilon > 0$ such that whenever $q_k$ has the same first coordinate as $p_k$ and $|p_k - q_k| < \varepsilon$ for every $k$, there are finitely supported positive variations $\tau_1, \dots, \tau_d$ with

$$\operatorname{spt}(\tau_k^+) = \{q_1, \dots, q_k, p_{k+1}, \dots, p_d\}.$$

## Depends on

- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)

## Proof depends on

- [Bridges between columns of a finitely supported variation](bridges-between-columns-of-a-variation.md)
- [Positive variations near a finitely supported positive variation](positive-variations-near-a-finitely-supported-variation.md)

## Proof route

The proof moves $p_k = (a, b)$ to $q_k = (a, b')$ by translating a row piece $\zeta \otimes \delta_b$, built with the bridge lemma, to height $b'$, and then restores the zero column means along the bridges. A proof must establish the quantitative choice of $\varepsilon$, the restoration step with explicit bounds, and positivity, via the lemma on nearby positive variations.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.3, Lemma B.9 and its proof.
