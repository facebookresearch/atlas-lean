# Urquhart: Tseitin formulas on expanders are hard for resolution

Urquhart proved that Tseitin parity formulas on suitable expander graphs need resolution refutations of exponential size.

**Theorem (Urquhart, 1987).** For a connected graph $G = (V, E)$ and a charge function $\chi : V \to \{0,1\}$ with $\sum_v \chi(v)$ odd, the Tseitin formula $T(G, \chi)$ has a variable $x_e$ for each edge and, for each vertex $v$, the CNF encoding of $\bigoplus_{e \ni v} x_e = \chi(v)$; it is unsatisfiable. There are a constant $c > 0$ and, for every even $n \ge 4$, a $3$-regular graph $G_n$ on $n$ vertices (an expander family) such that for every charge function $\chi$ on $V(G_n)$ with odd total charge, every resolution refutation of $T(G_n, \chi)$ has at least $2^{c n}$ clauses.

## Expansion

Urquhart's original argument tracks, for each clause in a refutation, the set of vertices whose parity constraints it depends on, and uses the expansion of $G_n$ to find a clause depending on a set of size about $n/2$ with a large boundary; a random restriction argument then shows exponentially many such clauses. With the later Ben-Sasson–Wigderson size–width relation, the bound also follows from a linear width lower bound proved by the same expansion.

Key unstated prerequisites needed before this node is ready for formalization:

- Tseitin formulas and their unsatisfiability by a parity count.
- Edge expansion of $3$-regular graphs and the resulting width lower bound.

## Depends on

None.

## Proof depends on

- [Ben-Sasson–Wigderson for general resolution](../../../propositional-logic/resolution-size-and-width/refutation-narrow.md)

## Sources

- A. Urquhart, "Hard examples for resolution", Journal of the ACM 34(1) (1987), 209–219, [doi:10.1145/7531.8928](https://doi.org/10.1145/7531.8928) (main theorem, stated in the abstract and Section 1).
