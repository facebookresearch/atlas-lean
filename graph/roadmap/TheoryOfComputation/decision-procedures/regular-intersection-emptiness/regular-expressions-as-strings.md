# Regular expressions as strings

A regular expression over an alphabet $\Sigma$ is written as a string over $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$, using alternation, concatenation and the Kleene star, with concatenation implicit and alternation written $\mid$. The symbol $\epsilon$ is the one-symbol expression denoting $\{\varepsilon\}$ and $\emptyset$ the one denoting the empty language, so both are letters of the string, not the languages themselves. $L(E)$ is the language the expression $E$ denotes. The source does not say whether the empty string counts as a regular expression.

Writing expressions as strings lets a set of expressions be a formal language, and lets one expression be padded by concatenating $\epsilon$ (the empty language $\emptyset$ is neutral only as an alternative, not under concatenation) so that two expressions have the same length.

## Depends on

- [Language denoted by a regular expression](../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Section 5 (the alphabet of a written regular expression and the use of $\epsilon$ and $\emptyset$ as padding) and Definition 6.
