# Shuffled regular-expression equivalence

Let $\Sigma$ be an alphabet and $\epsilon$ a padding symbol outside it, written as the one-symbol regular expression that denotes $\{\varepsilon\}$ and not as the empty word $\varepsilon$ itself. *Shuffled regular-expression equivalence* is the decision problem

- *given* a word $w = e_1 f_1 e_2 f_2 \cdots e_n f_n$ over $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$ such that $E = e_1 e_2 \cdots e_n$ and $F = f_1 f_2 \cdots f_n$ are regular expressions over $\Sigma$, where one of them may be padded by concatenating $\epsilon$ (the empty language $\emptyset$ is neutral only as an alternative, not under concatenation) so that the two have the same length,
- *decide* whether $L(E) = L(F)$.

Its positive instances form a language, and it is that language whose regular intersection emptiness problem is studied. Here both expression strings must be nonempty, so $n>0$.

## Depends on

- [Regular expressions as strings](regular-expressions-as-strings.md)
- [Language denoted by a regular expression](../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 6.
