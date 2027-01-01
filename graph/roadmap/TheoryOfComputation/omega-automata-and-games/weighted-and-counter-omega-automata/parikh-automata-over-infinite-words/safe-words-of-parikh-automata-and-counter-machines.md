# Deterministic Parikh automata check infinite runs of counter machines

There is an algorithm that, given a deterministic counter machine $M$ with a start line, computes two deterministic
[Parikh automata](parikh-automata-over-infinite-words.md) $(\mathcal{A}, C)$ and $(\mathcal{A}', C)$ with the same semilinear
set $C$ such that:

1. $(\mathcal{A}, C)$ accepts some infinite word under the safety condition if and only if the run of $M$ from its start line
   with all counters zero is infinite;
2. $(\mathcal{A}', C)$ accepts some infinite word under the co-Büchi condition if and only if $M$ has a configuration, reachable
   or not, from which its run is infinite.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Whether a counter machine has an infinite run from some configuration is undecidable](../../../equivalence-of-models/counter-machines/infinite-runs-from-arbitrary-configurations.md), for
  deterministic counter machines and their configurations

## Proof depends on

- [Prefix sums that follow a counter machine](prefix-sums-that-follow-a-counter-machine.md), for the automata and the set $C$

## Related results

- [Safe words of Parikh automata and the safety condition](safe-words-and-the-safety-condition.md): for a deterministic automaton the first statement says that there is an infinite word all of whose finite prefixes are accepted

## Expansion

The automaton $\mathcal A$ is the one of the linked page, and $\mathcal A'$ first reads an arbitrary configuration. No further steps need pages. A source check compares the first statement with the cited lemma.

## Sources

- The result is derived here. A reduction from two-counter machines to safe words of deterministic Parikh automata is in
  S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over Infinite Words", in *42nd IARCS Annual Conference on
  Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2022)*, Leibniz International Proceedings in
  Informatics 250, 2022, article 40, doi:[10.4230/LIPIcs.FSTTCS.2022.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40),
  Lemma 3 (not read; unverified).
