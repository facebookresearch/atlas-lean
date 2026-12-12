# Shuffled regular-expression equivalence

Throughout, $\Sigma$ is an alphabet of letters and $\epsilon$ is a padding symbol outside $\Sigma$, written as the one-symbol regular expression that denotes $\{\varepsilon\}$ and not as the empty word $\varepsilon$ itself.

*Shuffled regular-expression equivalence* is the decision problem

- *given* a word $w = e_1 f_1 e_2 f_2 \cdots e_n f_n$ over $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$ such that $E = e_1 e_2 \cdots e_n$ and $F = f_1 f_2 \cdots f_n$ are regular expressions over $\Sigma$, where one of them may be padded with $\epsilon$ or $\emptyset$ symbols so that the two have the same length,
- *decide* whether $L(E) = L(F)$.

Its positive instances form a language, and it is that language whose regular intersection emptiness problem is studied. The problem itself is PSPACE-complete, as equivalence of regular expressions is and the shuffled and sequential encodings translate into each other in quadratic time.

## Depends on

- [Regular expressions as strings](regular-expressions-as-strings.md)
- [Language denoted by a regular expression](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 6, and Section 5 (PSPACE-completeness of the shuffled encoding).
