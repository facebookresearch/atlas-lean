# The Boolean intermediate level characterizes ordinary pebble equivalence

For every $k\ge2$ and finite nonempty simple graphs $G,H$, the system $\mathrm{B\text{-}ISO}(k-\tfrac12)$ is solvable over the Boolean semiring if and only if $G\equiv_L^k H$. Equivalently, Duplicator can play indefinitely from the empty position in the ordinary $k$-pebble game without counting.

## Proof sketch

From equivalent pointed tuples, use their equivalence indicator as a Boolean weight. Conversely, when $k=2$, the singleton weights form a Boolean matrix $X$ with no zero row or column satisfying $AX=XB$ and $A^cX=XB^c$ for the adjacency matrices and their loop-free complements. This is Boolean isomorphism, so Theorem 4.6 gives $L^2$-equivalence. When $k\ge3$, level-two compatibility and matching enforce local-isomorphism support. Lemma 5.23 then gives a good tuple solution: a coordinate replacement in one part has a response in the matching part, without comparing their sizes.

## Depends on

- [Boolean isomorphism equations at integer and intermediate levels](boolean-isomorphism-levels.md)
- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [The ordinary reusable pebble game](ordinary-pebble-game.md)

## Proof depends on

- [The ordinary pebble game characterizes finite-variable logic](plain-game-characterization.md)
- [Good solutions in tuple coordinates](proof-components/good-tuple-solutions.md)
- [Boolean isomorphism and two-variable logic without counting](boolean-isomorphism.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §4.2, Definition 4.5 and Theorem 4.6; §5.3, the equations on p. 47, Theorem 5.20 and its proof using Lemma 5.23.
