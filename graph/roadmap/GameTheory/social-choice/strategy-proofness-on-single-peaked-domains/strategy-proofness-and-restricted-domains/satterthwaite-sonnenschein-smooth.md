# Satterthwaite-Sonnenschein serial dictatorship in differentiable exchange

In a differentiable exchange model, a strategy-proof allocation rule that is also nonbossy, regular and everywhere total is serially dictatorial.

**Setting.** Outcomes lie in an open set $Z\subseteq\mathbb R^m$ with $m\ge 2$ (allocations of public goods, or of private goods among agents). Each agent $i\in N=\{1,\dots,n\}$, $n\ge 2$, has a type $\theta_i$ in an open set $\Theta\subseteq\mathbb R^{\ell}$ indexing a rich class of smooth, strictly convex, strictly monotone preferences on $Z$. A *mechanism* is a continuously differentiable map $f:\Theta^N\to Z$; it is strategy-proof if no agent gains by reporting a false type. A profile $\theta$ is *regular* if the range of $f$ near $f(\theta)$ has dimension at least $2$ and the derivative $Df(\theta)$ has maximal rank there.

**Theorem (Satterthwaite and Sonnenschein 1981).** In their differentiable exchange model, a strategy-proof allocation rule that is also nonbossy, regular and everywhere total is serially dictatorial.

## Expansion

- Differentiate the strategy-proofness inequalities at a regular point to obtain first-order conditions: the derivative of $f$ in an agent's own report has its image in the tangent space of that agent's indifference surface. To describe the option set of this agent locally as a smooth manifold, assume in addition that this partial derivative has constant rank; the maximal rank of $Df(\theta)$ does not give this.
- Use nonbossiness, regularity and totality in the exchange model to order the agents serially: the first agent's option set does not depend on the other reports, the next agent's depends only on the first one's choice, and so on.
- Do not replace this by the claim that the derivative factors through a single agent: two agents who each select a smooth trade-off among their own disjoint private goods give a derivative of rank two without a single controller. The exchange model and the serial form of the conclusion are both needed.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Satterthwaite and Sonnenschein, Strategy-proof allocation mechanisms, Northwestern CMS-EMS discussion paper 395, published in Review of Economic Studies 48 (1981), 587-597](https://ideas.repec.org/p/nwu/cmsems/395.html)
