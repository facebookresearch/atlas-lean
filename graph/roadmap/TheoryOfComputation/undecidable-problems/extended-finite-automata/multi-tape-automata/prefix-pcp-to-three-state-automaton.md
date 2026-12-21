# From prefix PCP to a three-state automaton

There is an algorithm that takes a [prefix PCP instance](prefix-post-correspondence-problem.md) $P$ and outputs a
[two-tape automaton](multi-tape-automata-on-infinite-words.md) with exactly three states and a distinguished state $X$
for which the following conditions are equivalent:

- $P$ has no solution.
- $X$ is [universal](is-universal.md): it accepts every infinite configuration.
- $X$ has a [universal prefix](is-universal-prefix.md): there is a finite word $x$ over the product of the tape
  alphabets such that $X$ accepts $xy$ for every infinite configuration $y$.

The algorithm supplies the two finite tape alphabets and the transition table as part of its output.

## Depends on

- [The prefix Post correspondence problem](prefix-post-correspondence-problem.md)
- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Universal states](is-universal.md)
- [Universal prefixes](is-universal-prefix.md)

## Proof depends on

- [Runs](is-run.md)
- [Spelling an infinite word](spells.md)
- [Acceptance from a state](is-accepted.md)

## Informally uses

- [The construction for undecidability of universality](universality-of-a-state-of-a-multi-tape-automato.md)

## Sources

- T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape automata*, MFCS 2014, LNCS 8634,
  pp. 352–364. [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), §2.3, proof of Theorem 2.6, pp. 5–7,
  and Remark 2.7, p. 7; the construction it modifies is in the proof of Theorem 2.5, pp. 4–5.
