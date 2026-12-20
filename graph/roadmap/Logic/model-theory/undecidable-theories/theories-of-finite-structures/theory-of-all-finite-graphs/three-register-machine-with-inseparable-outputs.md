# A 3-register machine with recursively inseparable output-0 and output-1 sets

There exists a [3-register machine with input and output registers](three-register-machine-relational-coding.md) $M$ such that the sets

$$
\{k \in \mathbb{N} : M(k) = 0\} \qquad \text{and} \qquad \{k \in \mathbb{N} : M(k) = 1\}
$$

are disjoint and [recursively inseparable](../../recursively-inseparable.md).

## Remarks

The source's claims beyond the statement above. Nies fixes such a 3-register machine $M$ directly in the proof of Theorem 2.1 (p. 13), relying on the standard existence of recursively inseparable recursively enumerable sets and the universality of 3-register machines with input and output registers.

## Depends on

- [Relational coding of 3-register machine computations](three-register-machine-relational-coding.md)
- [Recursively Inseparable](../../recursively-inseparable.md)

## Proof depends on

- [Existence of recursively inseparable recursively enumerable sets](recursively-inseparable-re-sets-exist.md)
- [Single-tape and multi-stack machines recognize the same predicates](../../../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-iff-tm2-recogni.md)
- [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 2, proof of Theorem 2.1, pp. 11–13.
- A. W. Miller, *Lecture Notes in Recursion Theory*, University of Wisconsin, 3 December 2008, <https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf>: Section 8, Example 8.1, pp. 23–24.
