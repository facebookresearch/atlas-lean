# Shuffled encodings of a pair of regular expressions or strings

Two decision problems take a single word that interleaves a pair, letter by letter, rather than placing the two parts one after the other.

**Shuffled regular-expression equivalence.** The input is a word

$$w = e_1 f_1 e_2 f_2 e_3 f_3 \cdots e_n f_n$$

over $\Sigma \cup \{\emptyset, \epsilon, (, ), \mid, *\}$ such that $E = e_1 e_2 e_3 \cdots e_n$ and $F = f_1 f_2 f_3 \cdots f_n$ are [regular expressions written as strings](regular-expressions-as-strings.md) over $\Sigma$, using alternation, concatenation and Kleene star; the shorter expression may be padded with $\epsilon$ or $\emptyset$ so that the two have equal length. The question is whether $\mathcal{L}(E) = \mathcal{L}(F)$.

**Shuffled string equality with padding.** The input is a word

$$w = s_1 t_1 s_2 t_2 s_3 t_3 \cdots s_n t_n$$

with $s_i, t_i \in \Sigma \cup \{\epsilon\}$, and the question is whether $h(s_1 s_2 s_3 \cdots s_n) = h(t_1 t_2 t_3 \cdots t_n)$, where $h : (\Sigma \cup \{\epsilon\})^* \to \Sigma^*$ is the erasing homomorphism that fixes every symbol of $\Sigma$ and deletes $\epsilon$.

Both are stated as problems about a single word, so each defines a language, and one may ask the [regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md) for it: given a finite automaton, does it accept some word in that language? Equivalence of regular expressions is PSPACE-complete, and the shuffled encoding does not change that, since an instance can be converted between the shuffled and the sequential encoding in quadratic time.

## Depends on

- [Regular expressions written as strings](regular-expressions-as-strings.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Language denoted by a regular expression](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used: Definition 6 (shuffled regular-expression equivalence, with the padding convention and the remark that the problem stays PSPACE-complete) and Definition 7 (shuffled string equality with padding).
