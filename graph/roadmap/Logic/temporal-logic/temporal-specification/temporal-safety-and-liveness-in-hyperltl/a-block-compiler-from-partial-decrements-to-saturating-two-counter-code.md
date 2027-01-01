# A block compiler from partial decrements to saturating two-counter code

A source program has two counters in $\mathbb N$ and a nonempty table of instructions labeled $1,\ldots,n$. A configuration $(i,u,v)$ records the current label and both counter values. All destinations are labels in the table. Each instruction names one counter and two destinations, which may coincide.

- An increment adds one to the named counter and chooses either destination nondeterministically.
- A decrement has no successor at zero. At a positive value it subtracts one and makes the same kind of choice.
- A zero test takes the first destination at zero and the second otherwise. It changes neither counter.

An update leaves the other counter unchanged. The target language differs in two ways: a decrement at zero leaves the value at zero and still chooses a destination, and a halt instruction with no successor is available.

Fix natural-number encodings of both kinds of finite tables with decidable validity and computable encoding and decoding. On invalid source codes, let $F$ return the code of a single halt instruction. On a valid source code, let $F$ return the code of the following table. Keep labels $1,\ldots,n$ as *entries*. Number the $m$ decrements from $1$ to $m$ in increasing order of their labels. Add a halt at $h=n+m+1$.

- Copy increments and zero tests unchanged.
- For the $j$th decrement, put a zero test of its counter at its entry, with destinations $h$ at zero and $n+j$ otherwise. Put a saturating decrement of that counter at $n+j$ with the two original destinations.

Then $F:\mathbb N\to\mathbb N$ is total computable and always returns a valid target code. For every valid source table and every configuration at an entry, the possible configurations at the next entry in the compiled table are exactly the one-step source successors, including both counter values. Here the next entry is the first visit to any entry after at least one step, even if the label repeats. The block takes one step for an increment or test and two for an enabled decrement. A disabled decrement goes directly to $h$ with both counters unchanged and reaches no next entry.

## Depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md): the source instruction set.

## Proof depends on

- [Computable functions are closed under composition](../../../../TheoryOfComputation/computability/computable-functions-are-closed-under-composition.md)

## Sources

The compiler and the correspondence between steps and blocks are derived here.

- For the target machine conventions only: R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann, and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, LICS 2022, Article 56, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 2.5, p. 4 (not read; unverified).
