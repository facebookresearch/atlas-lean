# Shuffled equivalence of regular expressions

The words $e_1 f_1 e_2 f_2 \cdots e_n f_n$ whose odd positions spell a regular expression $E$ and whose even positions spell a regular expression $F$ with $L(E) = L(F)$: equivalence of regular expressions with the two expressions interleaved symbol by symbol.

Let $\Sigma$ be an alphabet and $\Gamma = \Sigma \cup \{\emptyset, \epsilon, (, ), |, *\}$, with the six symbols distinct and not in $\Sigma$. *Shuffled regular-expression equivalence* over $\Sigma$, written $\mathsf{Shuffled}{\equiv_{\mathsf{RegEx}}}$, is the language of the words

$$
w = e_1 f_1 e_2 f_2 \cdots e_n f_n \qquad (n \ge 1,\ e_i, f_i \in \Gamma)
$$

such that $E = e_1 e_2 \cdots e_n$ and $F = f_1 f_2 \cdots f_n$ are both [regular expressions over $\Sigma$ written as strings](regular-expressions-written-as-strings.md) and denote the same language, $L(E) = L(F)$. In particular $E$ and $F$ have the same length $n$, and every word over $\Gamma$ of odd length is outside the language.

## Depends on

- [Regular expressions written as strings](regular-expressions-written-as-strings.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Section 5, Definition 6.
