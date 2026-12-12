# Regular expressions written as strings

A regular expression over an alphabet $\Sigma$ is written as a word over $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$, using the operators alternation, concatenation and Kleene star, with $\emptyset$ for the empty language and $\epsilon$ for the expression denoting $\{\varepsilon\}$. Here $\epsilon$ is an alphabet symbol of the encoding, distinct from the empty word $\varepsilon$ it denotes.

Encoding expressions as strings is what lets a set of regular expressions be itself a formal language, so that an automaton can be given a set of expressions and one can ask whether it accepts an expression, or a pair of expressions, with a given property. The [regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md) for a property of expressions is stated over this encoding.

Two conventions matter when pairs of expressions are encoded together. The symbol $\epsilon$ is available as a padding symbol, so a pair of expressions of unequal length can be brought to a common length, and the padded expression still denotes the language the unpadded one denotes. Nothing in the encoding requires an expression to be in any normal form.

## Depends on

- [Language denoted by a regular expression](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used: Definition 6, which fixes the alphabet $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$, the three operators, and the padding of the shorter expression with $\epsilon$ or $\emptyset$.
