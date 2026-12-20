# The binomial random graph measure

For a vertex type $V$ and a real parameter $p\in[0,1]$, Mathlib defines the binomial random graph measure by pulling a Bernoulli random-subset measure on unordered pairs back along the map taking a simple graph to its edge set. In that subset model each off-diagonal pair is selected independently with probability $p$, and each fixed diagonal pair has probability zero of inclusion. The edge-set map is injective. The total pullback is zero if some measurable set of graphs has an image that is not null-measurable for the Bernoulli subset measure (not equal to a measurable set up to a null set). For countable $V$ the edge-set map is a measurable embedding, so this fallback does not apply. The definition is made for arbitrary $V$; for countable $V$ the result is a probability measure, with $p=0$ giving the point mass at the edgeless graph and $p=1$ the point mass at the complete graph. If $V$ has at most one vertex these two graphs coincide and the measure is concentrated on that sole graph for every $p$.

## Idea

For a finite vertex set the probability of a particular graph multiplies one factor of $p$ for every edge and one factor of $1-p$ for every missing off-diagonal edge. The total number of edges is random, not fixed in advance.

## Statements

- [Independent Bernoulli choices of edges](independent-bernoulli-choices-of-edges.md)
