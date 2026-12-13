# Universal σ-algebra and universally measurable maps

Let $X$ be a Polish space, that is, a separable topological space whose topology is induced by a complete metric, with its [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) $\mathcal B_X$, and let $\mathcal P(X)$ be the set of [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal B_X$. For $p \in \mathcal P(X)$, the *completion* $\mathcal B_X(p)$ of $\mathcal B_X$ with respect to $p$ is the collection of sets of the form $B \cup N$, where $B \in \mathcal B_X$ and $N \subseteq M$ for some $M \in \mathcal B_X$ with $p(M) = 0$. The *universal σ-algebra* of $X$ is

$$\mathcal U_X = \bigcap_{p \in \mathcal P(X)} \mathcal B_X(p),$$

and a set $E \in \mathcal U_X$ is called *universally measurable*.

If $Y$ is a separable topological space with its Borel σ-algebra $\mathcal B_Y$, $D \in \mathcal U_X$ and $f : D \to Y$, then $f$ is *universally measurable* if $f^{-1}(B)$, regarded as a subset of $X$, lies in $\mathcal U_X$ for every $B \in \mathcal B_Y$. The same definition applies to functions with values in $[-\infty, \infty]$, with the Borel σ-algebra of its order topology.

## Expansion

Statement prerequisites:

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6, the completion $\mathcal B_X(p)$, described by the sets $B \cup N$, before Definition 7.18; Definition 7.18 (universal σ-algebra) and Definition 7.20 (universally measurable functions), stated there for Borel spaces.
- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.1 (the universal completion of a σ-field as the intersection of its completions under all probability measures).
