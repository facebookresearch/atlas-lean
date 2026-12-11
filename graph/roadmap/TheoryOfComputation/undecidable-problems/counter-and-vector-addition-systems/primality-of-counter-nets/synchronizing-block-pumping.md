# Pumping the same block in several one-counter nets

The pumping argument for the block-partition net concerns a proposed intersection of $k$ one-counter-net languages and words with $k+1$ blocks of $a$'s followed by blocks of $b$'s and $c$'s. The block selected for pumping must be the same in every net. The witnessing words for the individual nets need not be the same.

## Expansion

In §4.3 the proof uses two bounds from §4.2 to find a common block index. Lemma 1 bounds the counter along a one-letter run with no positive cycle. Lemma 2 forces a nonnegative cycle in every sufficiently long one-letter run from a fixed configuration. Track where each bound enters the three forms of accepting runs on pp. 238–239. The synchronization in §4.4 must also align the lengths: its output is one word accepted by all the proposed factors and rejected by the block-partition net. Separate this argument from its adaptation in §5, where the suffix comes after a fixed prefix and the first counter of the block-partition net need not start at zero.

## Depends on

- [Counter nets](counter-nets.md)
- [The two-counter net for partitioning blocks](block-partition-net.md)

## Proof depends on

- [Counter bound without a positive cycle](counter-bound-without-positive-cycle.md) (Lemma 1).
- [Long one-letter runs contain a nonnegative cycle](long-one-letter-run-nonnegative-cycle.md) (Lemma 2).
- [A pumpable simple cycle in a one-letter run](pumpable-simple-cycle.md)
- [Pumping a one-letter run in factorial steps](factorial-pumping.md)

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §§4.1–4.4, pp. 235–241, and §5, p. 243.
