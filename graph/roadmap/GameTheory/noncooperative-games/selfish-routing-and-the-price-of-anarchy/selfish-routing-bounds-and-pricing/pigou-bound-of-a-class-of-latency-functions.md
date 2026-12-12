# Pigou bound of a class of latency functions

For a class $\mathcal{C}$ of nonnegative continuous nondecreasing latency functions on $[0, \infty)$, the *Pigou bound* is

$$
\alpha(\mathcal C) = \sup_{c \in \mathcal C}\ \sup_{r \ge 0}\ \sup_{x \ge 0} \frac{r\, c(r)}{x\, c(x) + (r - x)\, c(r)} \in [0, \infty],
$$

where a ratio whose denominator $x\, c(x) + (r - x)\, c(r)$ is $0$ counts as $1$, and the supremum over the empty class is $0$. It is the worst ratio between the equilibrium cost and the cost of an arbitrary split in a two-link Pigou network routing $r$ units over a link with latency $c$ and a link with constant latency $c(r)$. For a nonempty class, $\alpha(\mathcal C) \ge 1$ ([one-le-bound](../one-le-bound.md)).

## Sources

- Tim Roughgarden, "The Price of Anarchy is Independent of the Network Topology", Journal of Computer and System Sciences, 2003.
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013.
