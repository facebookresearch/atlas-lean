# Encoding accepting computations by tilings

Wolf’s tiling reduction turns the transitions of a nondeterministic Turing machine into tile types whose color matches enforce the machine transitions. In the square construction, the bottom boundary represents the input padded with blanks, the top represents a distinguished accepting configuration, and the left and right boundaries are white. Consecutive rows represent successive configurations; the accepting configuration can be repeated to fill additional rows.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)
- [Tile-set codes and boundary color lists](tile-set-and-boundary-codes.md)
- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Expansion

Describe the conversion to a machine with the distinguished accepting configuration, the corresponding tile types, and how rows of a valid tiling represent successive configurations. In the corridor simulation distinguish the prescribed top and bottom boundaries from the white side boundaries in the square construction.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, the account of van Emde Boas’s construction before Theorem 2 and the proofs of Theorem 2 and Corollary 1 (pp. 3–4).
