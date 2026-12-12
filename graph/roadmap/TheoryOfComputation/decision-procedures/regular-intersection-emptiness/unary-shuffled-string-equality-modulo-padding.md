# Unary shuffled string equality modulo padding

The unary case of shuffled string equality modulo padding: $|\Sigma| = 1$, and the instance is a word $w = s_1 t_1 s_2 t_2 \cdots s_n t_n$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$, the question being whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_n)$ for the homomorphism $h$ that fixes the one letter of $\Sigma$ and deletes $\epsilon$. With one letter the question is whether the odd and the even positions of $w$ carry equally many symbols other than $\epsilon$.

## Depends on

- [Shuffled string equality modulo padding](shuffled-string-equality-modulo-padding.md)

## Proof depends on

None.

## Remarks

The source's Definition 8 writes the first word of the question as $h(s_1 s_1 s_1 \cdots s_1)$. It is read here as $h(s_1 s_2 \cdots s_n)$, as its Definition 7 writes the same question in the general case.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 8, and the proof of Theorem 5 (the counting reading).
