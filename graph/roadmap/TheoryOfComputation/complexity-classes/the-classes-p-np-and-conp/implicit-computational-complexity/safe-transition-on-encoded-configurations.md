# A machine move permutes a complete six-block window

Suppose the finite encoded tape contains the scanned cell **and both adjacent cells**. Write $a,b,c$ for the left, scanned and right symbols, $q$ for the state, and $M=0^L1^L$ for the two marker blocks. The complete local word before a move is $[a][q]M[b][c]$, where brackets denote the fixed $L$-bit code of one state or symbol. If the machine writes $b'$ and enters state $q'$, its new local word, with the marker in its ordinary order, is

- $[a][b'][q']M[c]$ for a right move;
- $[q']M[a][b'][c]$ for a left move.

In either case the new $6L$ bits are a permutation of the old ones: the state and symbol can each be recoded by a permutation because their codes have fixed length and equal weight, and the remaining change reorders blocks. Section 5.5 uses this observation for the permutation step of a recursion on a safe argument: it first reverses the order of the two marker blocks to mark the move, then restores their order. The local permutation statement does not cover a window with a missing neighbor, even for a move away from that boundary.

## Depends on

- [Block encoding of a Turing machine configuration for BC±](block-encoding-of-machine-configurations.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 5.4 (pp. 215–216) for equal-weight codes; Section 5.5 (p. 216) for the two displayed moves and the marker permutation.
