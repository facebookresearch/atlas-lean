# Sum expectation eq top iff

Let $A$ be a nondeterministic finite automaton over a finite alphabet with a rational weight on
each transition. The value of a word is the least sum of weights along an accepting run, or
$+\infty$ if $A$ rejects the word. Let a Markov source with finitely many states emit letters until
it stops, where a stop can be reached with positive probability from each of its states. The
σ-algebra on the words is assumed to contain every one-word set. Then the value of the emitted word
has expectation $+\infty$ if and only if $A$ rejects some word that is emitted with positive
probability (Michaliszyn and Otop, arXiv:1908.04625v2, Remark 1).
