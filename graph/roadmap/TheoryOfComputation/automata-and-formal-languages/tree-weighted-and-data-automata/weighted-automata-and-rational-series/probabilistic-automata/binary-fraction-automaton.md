# A linearly ambiguous automaton for binary fractions

There is a [linearly ambiguous probabilistic automaton](linear-ambiguity.md) with three states and rational transition probabilities over $\{0,1\}$ that accepts the word $a_1\cdots a_n$ with probability

$$
\operatorname{bin}(a_1\cdots a_n)=\sum_{i=1}^n \frac{a_i}{2^i}.
$$

In particular the empty word has acceptance probability $0$. The initial state is not accepting. On reading $a\in\{0,1\}$ there, the automaton stays in that state with probability $1/2$ and goes to the absorbing state for digit $a$ with probability $1/2$. Only the absorbing state for digit $1$ is accepting. Both absorbing states stay put on either digit.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Linear ambiguity of a probabilistic automaton](linear-ambiguity.md)

## Proof depends on

- The product of transition probabilities along a run and the finite sum over its possible first exit times.

## Sources

- N. Fijalkow, C. Riveros and J. Worrell, “Probabilistic automata of bounded ambiguity”, *Information and Computation* 282 (2022), 104648, <https://doi.org/10.1016/j.ic.2020.104648>; [arXiv:2205.08175v2](https://arxiv.org/abs/2205.08175v2), §3, Figure 1 and the text immediately following it.
