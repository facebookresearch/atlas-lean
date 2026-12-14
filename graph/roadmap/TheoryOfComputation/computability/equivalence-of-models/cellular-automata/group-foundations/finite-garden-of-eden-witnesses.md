# Non-surjectivity has a finite Garden of Eden witness

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$ subshifts,
and $\tau \colon X \to Y$ a cellular automaton. The following are equivalent:

1. $\tau$ is surjective;
2. $\tau$ has no [Garden of Eden configuration](garden-of-eden-patterns.md);
3. $\tau$ has no Garden of Eden pattern.

So a cellular automaton that is not surjective has a finite witness, a Garden of Eden pattern, and every
configuration of $Y$ extending it lies outside $\tau(X)$.

**Proof sketch.** (1) and (2) say the same thing. If $p$ is a Garden of Eden pattern and $y \in Y$ extends it,
then $y \notin \tau(X)$, since otherwise $p$ would appear in $\tau(X)$; so (2) implies (3). If $y \in Y$ is not in
$\tau(X)$, then, $\tau(X)$ being a closed subset of $B^G$ and cylinders forming a neighborhood base, some cylinder
$V(y, \Omega)$ misses $\tau(X)$; the pattern $y|_\Omega$ appears in $Y$ but not in $\tau(X)$, so (3) implies (2).

## Depends on

- [Garden of Eden configurations and patterns over a group](garden-of-eden-patterns.md)

## Proof depends on

- [The image of a cellular automaton is a subshift](image-is-a-subshift.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.4, Proposition 3.13 and its proof.
