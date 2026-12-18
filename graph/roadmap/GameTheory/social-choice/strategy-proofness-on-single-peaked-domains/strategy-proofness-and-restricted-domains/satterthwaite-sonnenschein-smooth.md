# Satterthwaite-Sonnenschein local dictatorship

A smooth allocation mechanism under which truthful reporting is always optimal must, around every regular profile, let a single agent determine the outcome: strategy-proofness and differentiability together force local dictatorship.

**Setting.** Outcomes lie in an open set $Z\subseteq\mathbb R^m$ with $m\ge 2$ (allocations of public goods, or of private goods among agents). Each agent $i\in N=\{1,\dots,n\}$, $n\ge 2$, has a type $\theta_i$ in an open set $\Theta\subseteq\mathbb R^{\ell}$ indexing a rich class of smooth, strictly convex, strictly monotone preferences on $Z$. A *mechanism* is a continuously differentiable map $f:\Theta^N\to Z$; it is strategy-proof if no agent gains by reporting a false type. A profile $\theta$ is *regular* if the range of $f$ near $f(\theta)$ has dimension at least $2$ and the derivative $Df(\theta)$ has maximal rank there.

**Theorem (Satterthwaite and Sonnenschein 1981).** In their differentiable exchange model, a strategy-proof allocation rule that is also nonbossy, regular and everywhere total is serially dictatorial.

## Expansion

- Differentiate the strategy-proofness inequalities at a regular point to obtain first-order conditions: each agent's induced option set is locally a smooth manifold tangent to that agent's indifference surface.
- Use the rank condition at the regular point to show the derivative of the mechanism factors through a single agent's parameters.
- Integrate the local factorization over a neighbourhood to conclude one agent determines the outcome there.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Satterthwaite and Sonnenschein, Strategy-proof allocation mechanisms, Northwestern CMS-EMS discussion paper 395, published in Review of Economic Studies 48 (1981), 587-597](https://ideas.repec.org/p/nwu/cmsems/395.html)
