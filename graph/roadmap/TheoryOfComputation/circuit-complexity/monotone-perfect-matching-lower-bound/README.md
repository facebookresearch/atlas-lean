# Monotone circuits for bipartite perfect matching

Monotone circuit lower bounds for bipartite perfect matching, and the contrast with polynomial-size unrestricted Boolean circuits.

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)
- [Razborov's method of approximations: monotone circuits need at least the distance from a legitimate lattice](method-of-approximations-lower-bound.md)
- [$r$-closed families of an ambient family and their lattice](r-closed-families-and-their-lattice.md)
- [Closed families form a legitimate lattice](r-closed-families-form-a-legitimate-lattice.md)
- [Sunflower lemma for sets of at most $l$ elements](sunflower-lemma-for-sets-of-at-most-l-elements.md)
- [Closed families of small sets have few minimal members](closed-families-have-few-minimal-members.md)
- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)
- [A random two-colouring graph rarely has a perfect matching](a-random-two-coloring-graph-rarely-has-a-perfect-matching.md)
- [Error probability of the matching lattice on random perfect matchings](error-probability-on-random-perfect-matchings.md)
- [Edges of a forest fall into the two-colouring graph independently](edges-of-a-forest-fall-into-the-two-coloring-graph-independently.md)
- [Disjoint small matchings contain a large subfamily whose union is a forest](disjoint-matchings-contain-a-large-forest-subfamily.md)
- [Error probability of the matching lattice on random two-colouring graphs](error-probability-on-random-two-coloring-graphs.md)
- [Razborov's lower bound for monotone circuits computing perfect matching](razborov-perfect-matching-lower-bound-for-monotone-circuits.md)
- [Monotone circuits for bipartite perfect matching need superpolynomial size](monotone-flat-circuits-for-perfect-matching-need-superpolynomial-size.md)

*From the linked circuit model to Jukna's (derived, not stated by the source).* Jukna's circuits have fan-in-two AND and OR gates over the variables, and their size is the number of AND and OR gates. A well-formed monotone flat circuit of fan-in at most two becomes such a circuit without more non-input gates: drop each gate with a single argument by redirecting its uses to that argument, and propagate the constants given by AND and OR gates with empty argument lists, which removes gates or leaves the output constant (impossible for $f_m$, which is not constant for $m\ge1$). So the bound of [Razborov's lower bound for monotone circuits computing perfect matching](razborov-perfect-matching-lower-bound-for-monotone-circuits.md) counts the non-input gates of [Monotone circuits for bipartite perfect matching need superpolynomial size](monotone-flat-circuits-for-perfect-matching-need-superpolynomial-size.md), and a fortiori all gates.

*Consequence for unbounded fan-in (derived, not stated by the source).* A well-formed monotone flat circuit with $g$ gates, input gates included and gates of any fan-in, has a well-formed equivalent of fan-in at most two with at most $g^2$ gates: copy input gates, remove repeated arguments of each AND or OR gate (which does not change its value), keep a gate with at most two distinct arguments, and replace a gate with $k\ge3$ distinct arguments, all earlier gates so $k\le g-1$, by a chain of $k-1$ binary gates of the same kind whose last gate takes its place; the last gate still computes the output, and each original gate contributes at most $g$ gates. Hence, with the constant $c$ of [Monotone circuits for bipartite perfect matching need superpolynomial size](monotone-flat-circuits-for-perfect-matching-need-superpolynomial-size.md), a well-formed monotone flat circuit of any fan-in computing $f_m$ has at least $m^{(c/2)\log m}$ gates, again $m^{\Omega(\log m)}$.
