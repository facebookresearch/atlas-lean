# Deterministic Parikh automata check infinite runs of counter machines

There is an algorithm that, given a deterministic counter machine $M$ with a start line, computes two deterministic
[Parikh automata](parikh-automata-over-infinite-words.md) $(\mathcal{A}, C)$ and $(\mathcal{A}', C)$ with the same semilinear
set $C$ such that:

1. $(\mathcal{A}, C)$ accepts some infinite word under the safety condition if and only if the run of $M$ from its start line
   with all counters zero is infinite;
2. $(\mathcal{A}', C)$ accepts some infinite word under the co-Büchi condition if and only if $M$ has a configuration, reachable
   or not, from which its run is infinite.

## Expansion

A good expansion adds a page for the first statement in terms of finite words: a safe word of a Parikh automaton over
finite words is an infinite word all of whose finite prefixes are accepted, and the safety condition says that the
word is safe.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Whether a counter machine has an infinite run from some configuration is undecidable](../../../equivalence-of-models/counter-machines/infinite-runs-from-arbitrary-configurations.md), for
  deterministic counter machines and their configurations

## Sources

- The result is derived here. A reduction from two-counter machines to safe words of deterministic Parikh automata is in
  S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over Infinite Words", in *42nd IARCS Annual Conference on
  Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2022)*, Leibniz International Proceedings in
  Informatics 250, 2022, article 40, doi:[10.4230/LIPIcs.FSTTCS.2022.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40),
  Lemma 3 (not read; unverified).
