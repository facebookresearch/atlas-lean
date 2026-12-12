# Complementation of a deterministic timed language

Given a deterministic timed automaton $B$ over a finite alphabet $\Sigma$, one can compute a deterministic timed automaton $B'$ over $\Sigma$ with

$$
L(B')=T(\Sigma)\setminus L(B),
$$

where $T(\Sigma)$ consists of all finite words with nonnegative, nondecreasing real timestamps, including the empty word.

## Depends on

- [Timed words and their recognition](reset-point-timed-automata.md)
- [Deterministic timed recognizers](deterministic-recognizers.md)

## Proof depends on

- [Totalization of deterministic timed automata](total-deterministic-recognizers.md)

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §1.1, p. 9:2 (closure under complement), §5, p. 9:18 (total automata), and §7, Lemma 7.2, p. 9:22 (computing the complement automaton).
