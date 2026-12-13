# Labeled Markov chains on finite words

A *labeled Markov chain* is a non-negative weighted automaton $\langle Q,\Sigma,M,F\rangle$ such that, for all $q\in Q\setminus F$,

$$
\sum_{q'\in Q}\sum_{a\in\Sigma}M(a)(q,q')=1,
$$

and $M(a)(q,q')=0$ for all $a\in\Sigma$, $q\in F$ and $q'\in Q$.

## Depends on

- [Non-negative rational weighted automata and word weights](nonnegative-rational-weighted-automaton.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Definition 2.4, p. 40:5.
