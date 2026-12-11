# From one superflat graph to a stable class

If a class of simple undirected graphs is superflat, then it is stable. The order-pattern bound for a fixed formula must work across the whole class; it is not enough to know that each member is stable on its own.

## Proof

Suppose instead that one formula has an order pattern of size $n$ in a member $A_n$ for every positive $n$. To each $A_n$ add a new vertex $c_n$ adjacent to every vertex of $A_n$. Let $G$ be the disjoint union of these augmented graphs. The open neighbourhood of $c_n$ induces exactly $A_n$, even when $A_n$ is disconnected.

The graph $G$ is superflat. Indeed, a subdivided clique with at least three branch vertices is connected and so lies in one summand. If it uses $c_n$ as a branch vertex, discard that branch vertex; if it uses $c_n$ inside a path, discard one of that path's endpoints. Discard also the paths incident with the discarded vertex. At the cost of at most one branch vertex, a subdivision with the same edge lengths remains in $A_n$. Arbitrarily large exact subdivisions at a fixed depth in $G$ would therefore violate the uniform exclusion in the class.

By Podewski–Ziegler, $G$ is stable. But relativizing all quantifiers of the original formula to neighbours of a parameter $z$ gives one graph formula: in the $n$th pattern include $c_n$ in each parameter tuple for $z$. It realizes the original size-$n$ pattern in $G$. This contradicts stability of the single graph $G$.

## Depends on

- [Superflat graph classes](superflat-classes.md)
- [Stability and dependence for classes of structures](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [The Podewski–Ziegler theorem for a single graph](superflat-graphs-are-stable.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §3, Remark 3, Fact 4 and the proof of Lemma 5.
