# One machine transition on a safe configuration argument

For a fixed machine with block width $L$, one move on an encoded configuration is represented by a $\mathrm{BC}^{\pm}$ function $\operatorname{transition}(:c)$ with a single **safe** argument, provided the tape window contains the cells used by the move.

The six consecutive $L$-bit blocks around the head contain the symbol to its left, the state, the two marker blocks, the scanned symbol and its right neighbor. A selected permutation rewrites this window with the new state, symbol and head position. Replacing one code by another uses only a permutation of bits because all codes have the same number of ones. During the move the marker $0^L1^L$ is changed to $1^L0^L$. A first recursion on the safe word uses the $6L$-bit permutation table; a second uses a $2L$-bit table to restore the old marker order before the next move.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 5.5, “Transition” (p. 216), including the two displayed configurations for right and left moves.
