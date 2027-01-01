# Selecting covering open intervals with overlap at most two

Let $\mathcal I$ be a finite set of bounded open intervals $(a,b)\subset\mathbb R$ with $a<b$, and let $S\subseteq\mathbb R$ be a set contained in their union. Then some subset $\mathcal J\subseteq\mathcal I$ still contains $S$ in its union, and no point of $\mathbb R$ lies in more than two intervals of $\mathcal J$.

The intervals of $\mathcal J$ are intervals of $\mathcal I$, unchanged: none is enlarged or shrunk. Intervals may share an endpoint, and no measure enters. If $S$ is empty, $\mathcal J$ may be empty.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): a bounded open interval $(a,b)$ with $a<b$ is the open ball of radius $(b-a)/2$ about $(a+b)/2$.

## Proof depends on

None.

## Expansion

- Establish the interval-selection statement in Lean or locate a settling source for it.

## Sources

- The selection is derived here. It is the step of the weak estimate in the proof sketch on the page on uncentered maximal inequalities for Radon measures on the line, whose estimates Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.5, Remark 4.37, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114), states without a proof.
