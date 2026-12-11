# Word encoding of corridor tiling instances

Wolf’s corridor instance consists of a tile set and two boundary colorings of equal length. Corollary 1 concerns their encoding as words, with top and bottom but no left or right boundary fields.

## Depends on

- [Tileability of a corridor with prescribed top and bottom colors](corridor-tileability.md)
- [Tile-set codes and boundary color lists](tile-set-and-boundary-codes.md)

## Proof depends on

None.

## Expansion

Specify the word alphabet and serialization of the tile set and the two color lists. Identify the positive words by decoding them to tileable triples; specify which words do not encode a triple. Definition 4 states the predicate on the data, not a word grammar.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Definition 4 and the proof of Corollary 1 (p. 4).
