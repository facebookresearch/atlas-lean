# Reduction maps modulo powers of an ideal

Reducing a class modulo a lower ideal power can forget information: its kernel describes which classes are lost. For successive positive levels the map can still detect whether a given class is a unit. The module version below concerns a different map, from a quotient of $I^aN$ **into** a quotient of $M$. The target is $M/I^cN$, where the ideal power $I^c$ acts on the chosen submodule $N$; $N$ need not equal $M$. These are statements about individual quotient levels; no passage to a completion or finiteness of the quotient set is assumed.

## Reduction of rings

- [Reduction from a higher ideal power to a lower one](reduce-to-a-lower-power.md)
- [The kernel of reduction between nested quotient rings](kernel-of-further-reduction.md)
- [A unit at positive precision is already a unit one level higher](units-at-positive-levels.md)

## Layers of a submodule

- [The map from a filtration layer to an ambient quotient](the-map-from-a-filtration-layer.md)
- [A filtration-layer representative in the ambient module](representative-in-the-ambient-module.md)
- [The filtration-layer map is injective](injectivity-of-the-layer-map.md)
- [The image consists of classes represented in the filtration step](image-of-the-layer-map.md)

## Related results

- [Bounding the number of residue classes modulo an ideal power](https://github.com/facebookresearch/atlas-lean/blob/24d5c061d93553fdc76205ca2d55695d57212d6b/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/finite-indices-of-ideal-products-and-powers/a-bound-for-the-size-of-a-power-quotient.md)
- [Building a ring map from its adic reductions](https://github.com/facebookresearch/atlas-lean/blob/23346e618c1ac18f8eb96a9d5bb1825099baec91/graph/roadmap/RingTheory/local-rings/adic-completion-scalars-inverse-limits-and-local/ring-maps-from-compatible-adic-reductions/ring-map-from-all-levels.md)
- [The quotient module is isomorphic to the image ideal](https://github.com/facebookresearch/atlas-lean/blob/0e99eef1819689076f374bacf3f1c1d5b72aeaf7/graph/roadmap/RingTheory/algebras-and-differentials/conormal-module-of-an-ideal/conormal-as-an-image-ideal.md)
- [The completed inclusion of a filtration step has image the reduction kernel](https://github.com/facebookresearch/atlas-lean/blob/7976a2c83bc163251c39895e26ea62bf18609d46/graph/roadmap/RingTheory/local-rings/adic-completion/functoriality-of-adic-completions/image-of-a-completed-filtration-step.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, for the quotient tower over a commutative ring.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.8), pp. 19–20, for nested quotients, and (20.11), p. 118, for the filtration by powers of an ideal.
