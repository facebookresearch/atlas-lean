# Origin transducers and resynchronizers

Origin semantics records which input position produced each output letter. Bounded traversal
characterizes containment up to a bounded regular resynchronizer. The pages below also compare
left shifts with rational witnesses and explain why tape boundedness on empty input is undecidable.

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Bounded traversal of a pair of origin graphs](traversal-of-origin-graphs.md)
- [One bounded resynchronizer covers every pair with a given traversal bound](one-bounded-resynchronizer-for-each-traversal-bound.md)
- [An MSO resynchronizer is bounded exactly when it has limited traversal](limited-traversal-characterizes-bounded-mso-resynchronizers.md)
- [Uniform traversal characterizes containment up to bounded regular resynchronization](uniform-traversal-characterizes-regular-resynchronizability.md)
- [Tape boundedness on empty input is undecidable](empty-input-tape-boundedness-is-undecidable.md)
- [Rational witnesses lie between left shifts and bounded regular witnesses](rational-witnesses-between-shifts-and-bounded-regular-witnesses.md)
- [Synthesis of rational resynchronizers for one-way transducers is undecidable](synthesis-of-rational-resynchronizers.md)

For two-way transducers, origin containment up to a given bounded regular resynchronizer is
decidable. The existence of a bounded regular witness is also decidable for two unambiguous
two-way transducers
(Kuperberg and Martens, [MFCS 2020](https://doi.org/10.4230/LIPIcs.MFCS.2020.58),
[full version](https://arxiv.org/abs/2002.07558v3), Theorems 9 and 10).
