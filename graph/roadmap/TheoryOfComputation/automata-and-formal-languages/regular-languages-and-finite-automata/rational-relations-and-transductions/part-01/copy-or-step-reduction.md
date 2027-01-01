# From configuration length to trailing by copying or stepping

There is an algorithm that takes the finite description of a [single-tape machine](blank-tape-configuration-length.md)
$M$ that writes only nonblank symbols and returns an [unambiguous NFT](finite-valued-transducers.md) $T_M$ such that

$$
T_M\text{ has unbounded trailing}
\quad\Longleftrightarrow\quad
M\text{ reaches arbitrarily long configurations on the blank tape}.
$$

Here unbounded trailing means that no [trailing bound](bounded-trailing.md) works. The same construction works
for every $M$, without knowing whether its run halts. The output transducer is functional and hence finite-valued.

## Depends on

- [Configuration length for a machine that writes only nonblank symbols](blank-tape-configuration-length.md)
- [Finite-valued, functional and unambiguous transducers](finite-valued-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)

## Proof depends on

- [Mapping reductions are computed by multi-stack machines](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Remarks

The source's claims beyond the statement above. In the construction of §VI (Figure 4 and Claims 21–22), the
input lists configurations separated by a fresh symbol, then gives a mode marker. The configurations need not
form a computation. The transducer guesses the mode at the start and checks the guess at the end. In copy mode
it reproduces the list. In step mode it emits the fixed initial configuration followed by the one-step successors
of the listed configurations, rejecting if a successor is missing. In either mode it rejects malformed input.
Only one guess can succeed, and there are no more choices after that guess. Agreement between the two outputs
forces the complete configurations in their common prefix to follow the actual run from the blank tape.
Along that run the step mode leads by one configuration, up to a constant for the small buffer used to compute
a successor. This is how the length of a configuration controls the size of the trail.

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §VI, construction after Corollary 20, Figure 4 and Claims 21–22.
