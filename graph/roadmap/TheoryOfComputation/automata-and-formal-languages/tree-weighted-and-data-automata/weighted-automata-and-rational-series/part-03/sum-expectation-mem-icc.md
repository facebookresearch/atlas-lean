# Sum expectation mem Icc

Let $A$ be a nondeterministic finite automaton over a finite alphabet with a rational weight on
each transition. The value of a word is the least sum of weights along an accepting run, or
$+\infty$ if $A$ rejects the word. Let a Markov source with finitely many states emit letters until
it stops, where a stop can be reached with positive probability from each of its states. The
σ-algebra on the words is assumed to contain every one-word set. Suppose that all weights lie
between the rational numbers $a$ and $b$, and that $A$ accepts every word that is emitted with
positive probability. Then the expectation of the value of the emitted word lies between $aE$ and
$bE$, where $E$ is its expected length (Michaliszyn and Otop, arXiv:1908.04625v2, Remark 1). Taking
the minimum and maximum of the weights as $a$ and $b$ gives the extreme-weight version if there is
at least one transition.
