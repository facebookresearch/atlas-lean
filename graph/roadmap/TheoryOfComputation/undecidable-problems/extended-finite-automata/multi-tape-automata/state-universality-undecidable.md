# State universality is undecidable already for two tapes and three states

Given a finite $d$-tape automaton on infinite words and a state $q$, no algorithm decides whether $q$ is universal. That is, no algorithm decides whether **every** configuration (one infinite word per tape) is spelled by **some** infinite run from $q$. Each transition consumes a nonempty finite word on each tape; those words may have different lengths.

The problem remains undecidable for automata with exactly two tapes and exactly three states. The finite tape alphabets and transition table are part of the input, not fixed in advance.

## Proof sketch

Jolivet and Kari construct the three-state automaton effectively from a prefix Post correspondence instance. A universality test on its distinguished state $X$ would decide the prefix correspondence problem by reversing the answer: $X$ is universal precisely for instances with no solution.

## Depends on

- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Universal states](is-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The prefix Post correspondence problem is undecidable](prefix-post-correspondence-undecidable.md)
- [A prefix correspondence solution is equivalent to nonuniversality of the start state](prefix-solution-iff-nonuniversal.md)

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), §§2.1 and 2.3, Theorem 2.5.
