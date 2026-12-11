# Ring maps from compatible adic reductions

How much of a map into $S$ can one recover by reducing its values modulo smaller and smaller ideal powers? If $S$ is complete and separated for the $I$-adic topology, a compatible family of ring maps to its quotients determines a unique map into $S$. The source is not being completed. One can also keep a strictly increasing sequence of powers: successive compatibility is enough, and reducing the lift at a selected power returns the map prescribed there.

## All powers: construction, reductions and uniqueness

- [Building a ring map from its adic reductions](ring-map-from-all-levels.md)
- [Reducing the lifted ring map recovers each prescribed map](reduction-of-the-ring-map.md)
- [A ring map with the prescribed reductions is the lift](uniqueness-of-the-ring-map.md)

## Keeping the base algebra structure

- [Lifting compatible maps of algebras over a fixed base](lifting-over-the-base-ring.md)
- [The algebra lift recovers the prescribed maps over the base](reduction-of-the-algebra-map.md)

## A strictly increasing sequence of powers

- [Adjacent compatibility implies compatibility between all chosen powers](adjacent-transitions.md)
- [Building a ring map from strictly increasing powers](ring-map-from-selected-levels.md)
- [Reduction at a selected power returns the original map](reducing-at-selected-levels.md)
- [The chosen reductions uniquely determine the lifted ring map](uniqueness-at-selected-levels.md)

## Related results

- [Adically complete modules](../../adic-completion/adically-complete-module.md)
- [The adic completion of a module as compatible residues](https://github.com/facebookresearch/atlas-lean/blob/7976a2c83bc163251c39895e26ea62bf18609d46/graph/roadmap/RingTheory/local-rings/adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md)
- [Building a linear map into a completion from compatible quotient maps](https://github.com/facebookresearch/atlas-lean/blob/dd4361edcc8c5157f6e089308b0b8eacee7e4219/graph/roadmap/RingTheory/local-rings/adic-completion/cauchy-representatives-for-adic-completion/compatible-linear-maps-into-completion.md)
- [Cofinal residues detect equality of functions into a separated module](https://github.com/facebookresearch/atlas-lean/blob/dd4361edcc8c5157f6e089308b0b8eacee7e4219/graph/roadmap/RingTheory/local-rings/adic-completion/cauchy-representatives-for-adic-completion/cofinal-residue-tests-for-equality.md)
- [Completeness at a maximal ideal forces locality](https://github.com/facebookresearch/atlas-lean/blob/13b6af8e632be894161bb4ec30a27860798200d8/graph/roadmap/RingTheory/local-rings/adic-completion/maximal-ideals-and-residue-fields-in-completions/complete-at-a-maximal-ideal.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.5), pp. 131–132, for the module inverse limit and its projection and uniqueness properties; Proposition (22.8), pp. 132–133, for completion as an inverse limit of filtered quotients.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, for the quotient tower defining the completion of a ring.
