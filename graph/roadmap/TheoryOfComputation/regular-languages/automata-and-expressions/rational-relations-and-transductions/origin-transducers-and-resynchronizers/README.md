# Origin transducers and resynchronizers

Origin semantics records which input position produced each output letter. The traversal pages
characterize containment up to bounded regular resynchronization. The lower-to-upper reduction
and the four results that use it have expansion notes about simulating the first move on a blank
tape and obtaining a uniform left-shift witness.

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Bounded traversal of a pair of origin graphs](traversal-of-origin-graphs.md)
- [One bounded resynchronizer covers every pair with a given traversal bound](one-bounded-resynchronizer-for-each-traversal-bound.md)
- [An MSO resynchronizer is bounded exactly when it has limited traversal](limited-traversal-characterizes-bounded-mso-resynchronizers.md)
- [Uniform traversal characterizes containment up to bounded regular resynchronization](uniform-traversal-characterizes-regular-resynchronizability.md)
- [Tape boundedness on empty input is undecidable](empty-input-tape-boundedness-is-undecidable.md)
- [Tape boundedness reduces to containment of the lower transducer in the upper](tape-boundedness-reduces-to-origin-containment.md)
- [One-way origin containment is undecidable for classes containing all left shifts](one-way-origin-containment-for-shift-containing-classes.md)
- [Containment up to bounded regular resynchronization is undecidable](two-way-regular-origin-containment-is-undecidable.md)
- [Equivalence up to bounded regular resynchronization is undecidable for one-way transducers](one-way-regular-origin-equivalence-is-undecidable.md)
- [Rational witnesses lie between left shifts and bounded regular witnesses](rational-witnesses-between-shifts-and-bounded-regular-witnesses.md)
- [Rational resynchronizability is undecidable even under classical inclusion](rational-origin-containment-under-classical-inclusion.md)
- [Synthesis of rational resynchronizers for one-way transducers is undecidable](synthesis-of-rational-resynchronizers.md)

The undecidability results quantify over the resynchronizer. By contrast, containment for a fixed
bounded regular resynchronizer is decidable, as is the existence problem for two unambiguous
two-way transducers (Kuperberg and Martens, [MFCS 2020](https://doi.org/10.4230/LIPIcs.MFCS.2020.58),
[full version](https://arxiv.org/abs/2002.07558v3), Theorems 9 and 10).
