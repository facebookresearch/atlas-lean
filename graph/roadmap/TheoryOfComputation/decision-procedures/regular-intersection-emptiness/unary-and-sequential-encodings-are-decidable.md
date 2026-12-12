# The unary shuffled and sequential encodings are decidable

Two variants of [shuffled string equality with padding](shuffled-encodings-of-pairs.md) have a decidable [regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md), in contrast to the shuffled encoding over an alphabet with at least two letters.

**Unary shuffled string equality.** The input is a word $w = s_1 t_1 s_2 t_2 \cdots s_n t_n$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$ and $\lvert \Sigma \rvert = 1$, and the question is whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_n)$ for the erasing homomorphism $h$ that fixes $\Sigma$ and deletes $\epsilon$. The regular intersection emptiness problem for it is decidable: the language is context-free, since a word belongs to it exactly when the odd and the even positions carry the same number of symbols different from $\epsilon$, which a deterministic pushdown automaton checks, and emptiness of the intersection of a context-free language with a regular one is decidable.

**Sequential string equality with padding.** The input is a word $w = s_1 s_2 \cdots s_n \diamond t_1 t_2 \cdots t_{n'}$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$ and a separator $\diamond$ not in $\Sigma \cup \{\epsilon\}$, and the question is whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_{n'})$, where $h$ fixes $\Sigma \cup \{\diamond\}$ and deletes $\epsilon$. The regular intersection emptiness problem for it is decidable as well.

So for this family it is the shuffled encoding over a larger alphabet, not the underlying question of string equality, that makes the problem undecidable.

## Depends on

- [Shuffled encodings of a pair of regular expressions or strings](shuffled-encodings-of-pairs.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)

## Proof depends on

None.

## Remarks

The source writes the unary question as $h(s_1 s_1 s_1 \dots s_1) = h(t_1 t_2 t_3 \dots t_n)$ in Definition 8, repeating $s_1$ on the left where the other definitions in the same family index the letters. Read literally that left side does not depend on $s_2, \ldots, s_n$, and the proof of Theorem 5, which counts the non-$\epsilon$ symbols at the odd and the even positions, uses the indexed reading; the indexed reading is used above. The separator is written $\$$ in the source and $\diamond$ here.

The source's Remark 1 leaves open the regular intersection emptiness problem for the sequential, the unary-shuffled and the unary-sequential encodings of regular-expression equivalence, which are defined in the same way as these variants of string equality.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used: Definition 8 with Theorem 5 (the unary shuffled encoding and its decidability through context-freeness), Definition 9 with Theorem 6 (the sequential encoding and its decidability), and Remark 1 (the open cases).
