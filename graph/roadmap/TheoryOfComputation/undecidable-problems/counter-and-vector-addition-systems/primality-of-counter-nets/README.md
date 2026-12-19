# Primality of counter nets

Counter nets, finite automata with counters over the natural numbers and no zero tests, and the undecidable question whether a counter net's language is an intersection of languages of counter nets of lower dimension.

- [Counter Net](counter-net.md)
- [Vec Diff](vec-diff.md)
- [Is Deterministic](is-deterministic.md)
- [Is Run](is-run.md)
- [Is Accepting](is-accepting.md)
- [Language](language.md)
- [Zero-dimensional counter nets accept exactly the regular languages](is-regular-iff-exists-zero-cn-language.md)
- [Counter nets](counter-nets.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

The two decision problems differ in how many lower-dimensional nets are allowed: primality rules out every finite intersection, whereas dimension-minimality rules out a single equivalent net. For one-counter nets both are undecidable because regularity is undecidable. The two-counter result uses the following witness and reduction instead. In contrast, regularity of deterministic counter nets is decidable (Almagor, Avni, Sinclair-Banks and Yeshurun, [FoSSaCS 2024](https://doi.org/10.1007/978-3-031-57231-9_11), §1 and Theorem 3).

- [The two-counter net for partitioning blocks](block-partition-net.md)
- [Counter bound without a positive cycle](counter-bound-without-positive-cycle.md)
- [Long one-letter runs contain a nonnegative cycle](long-one-letter-run-nonnegative-cycle.md)
- [A pumpable simple cycle in a one-letter run](pumpable-simple-cycle.md)
- [Pumping a one-letter run in factorial steps](factorial-pumping.md)
- [Pumping the same block in several one-counter nets](synchronizing-block-pumping.md)
- [The block-partition net is prime](block-partition-net-is-prime.md)
- [Language containment for one-counter nets is undecidable](one-counter-language-containment.md)
- [The separator construction for two one-counter nets](separator-construction.md)
- [Containment makes the second counter unnecessary](containment-case.md)
- [Non-containment makes the separator net prime](non-containment-case.md)
- [Primality is undecidable for two-counter nets](two-counter-primality-undecidable.md)
- [Dimension-minimality is undecidable for two-counter nets](two-counter-dimension-minimality-undecidable.md)
