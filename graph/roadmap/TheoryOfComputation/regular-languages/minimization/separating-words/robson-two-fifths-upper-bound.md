# Robson’s two-fifths upper bound for separating words

Let $S(n)$ be the largest number of states needed to separate a pair of distinct binary words of common length $n$ by a complete deterministic finite automaton. Robson’s bound is

$$
S(n)=O\!\left(n^{2/5}(\log n)^{3/5}\right).
$$

## Depends on

- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [Prefix identification in Robson’s separating automata](prefix-identification-in-robsons-bound.md)
- [One of two binary extensions has no short period](nonperiodic-binary-extension.md)
- [The least period bounds the spacing of occurrences](spacing-of-occurrences-of-a-word.md)
- [Prime number theorem](../../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Sources

- J. M. Robson, [“Separating strings with small automata”](https://gwern.net/doc/cs/algorithm/1989-robson.pdf), *Information Processing Letters* 30 (1989), pp. 209–214, §3, Theorem 3, pp. 213–214; §1 fixes the binary alphabet.
- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), §1 (the bound in worst-case notation).
