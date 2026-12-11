# Finiteness of the counter machine characterizes determinisability

Let $M$ be a four-counter lossy counter machine. Let $A$ be the one-register nondeterministic automaton constructed to recognize the complement of the reversal-encodings of its runs from the initial zero configuration. The set $\operatorname{Reach}(M)$ is finite if and only if $L(A)$ is recognized by some deterministic register automaton.

## Depends on

- [Reachability from zero with four lossy counters](four-counter-reachability-from-zero.md)
- [One register recognizes the complement of the run encodings](one-register-recognition-of-bad-run-encodings.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

- [Bounded counter sums give deterministic recognition of run encodings](bounded-counter-sums-and-deterministic-run-encodings.md)
- [Infinite reachability precludes deterministic recognition of run encodings](infinite-reachability-precludes-deterministic-run-recognition.md)
- [Deterministically recognizable data languages are closed under complement](compl.md)

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=30), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, Lemma 8.2, p. 9:30.
