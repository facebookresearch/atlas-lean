# Ring maps from compatible adic reductions

Let $R$ be a unital semiring, not necessarily associative or commutative under multiplication, and $S$ a commutative ring with identity. Let $I$ be an ideal such that $S\to\varprojlim_n S/I^n$ is bijective. Suppose $f_n:R\to S/I^n$ are unital homomorphisms for $n\ge0$ and agree under the transition maps from $S/I^n$ to $S/I^m$ whenever $m\le n$, with $I^0=S$. Let $F:R\to S$ be the lift: $F(x)$ is the element of $S$ whose image in $\varprojlim_n S/I^n$ is $(f_n(x))_n$. If a unital homomorphism $H:R\to S$ satisfies $q_n\circ H=f_n$ for every $n$, where $q_n:S\to S/I^n$ is reduction, then $H=F$.

## Idea

For each input, the proposed images in the quotients form a compatible sequence. Completeness supplies an element with those residues; separation says another choice cannot have the same residues. This is a property of the target ring, not a completeness condition on the source.

Related reading: [Adically complete modules](../../adic-completion/adically-complete-module.md), [The adic completion of a module as compatible residues](../../adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md).

## Statements

- [A ring map with the prescribed reductions is the lift](uniqueness-of-the-ring-map.md)
- [Building a ring map from its adic reductions](ring-map-from-all-levels.md) — constructs the lift value by value.
- [Reducing the lifted ring map recovers each prescribed map](reduction-of-the-ring-map.md) — checks the required projection at each power.
- [Lifting compatible maps of algebras over a fixed base](lifting-over-the-base-ring.md) — retains a fixed base-algebra structure while lifting.
- [The algebra lift recovers the prescribed maps over the base](reduction-of-the-algebra-map.md) — checks the projection equations as algebra maps.
- [Adjacent compatibility implies compatibility between all chosen powers](adjacent-transitions.md) — reduces compatibility on a subsequence to adjacent levels.
- [Building a ring map from strictly increasing powers](ring-map-from-selected-levels.md) — uses a strictly increasing sequence of powers instead of all powers.
- [Reduction at a selected power returns the original map](reducing-at-selected-levels.md) — checks projection at each chosen level.
- [The chosen reductions uniquely determine the lifted ring map](uniqueness-at-selected-levels.md) — shows the selected levels already determine the lift.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.5), pp. 131–132, for the module inverse limit and its projection and uniqueness properties; Proposition (22.8), pp. 132–133, for completion as an inverse limit of filtered quotients.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, for the quotient tower defining the completion of a ring.
