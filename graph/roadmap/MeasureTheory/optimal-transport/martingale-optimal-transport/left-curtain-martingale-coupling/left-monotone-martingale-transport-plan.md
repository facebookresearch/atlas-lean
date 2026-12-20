# Left-monotone martingale transport plans

Let $\mu, \nu$ be Borel probability measures on $\mathbb R$ with finite first moments, and $\Pi_M(\mu, \nu)$ the set of [martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/martingale-transport-plans.md) from $\mu$ to $\nu$: the Borel probability measures $\pi$ on $\mathbb R\times\mathbb R$ with first marginal $\mu$ and second marginal $\nu$ for which a regular conditional distribution $\pi_x$ of the second coordinate given the first has finite first moment and mean $\int y\,\pi_x(dy)=x$ for $\mu$-almost every $x$.

A martingale transport plan $\pi$ is *left-monotone* if there is a Borel set $\Gamma \subseteq \mathbb R \times \mathbb R$ with $\pi(\Gamma) = 1$ such that there are no $(x, y^-), (x, y^+), (x', y') \in \Gamma$ with

$$x < x' \quad\text{and}\quad y^- < y' < y^+ .$$

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Definition 1.4.
