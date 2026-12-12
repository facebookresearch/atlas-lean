# Sequential string equality modulo padding

Let $\Sigma$ be an alphabet, $\epsilon$ a padding symbol outside it and $\diamond$ a separator outside both, written $\$$ in the source. *Sequential string equality modulo padding* is the decision problem

- *given* a word $w = s_1 s_2 \cdots s_n \diamond t_1 t_2 \cdots t_{n'}$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$,
- *decide* whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_{n'})$, where $h : (\Sigma \cup \{\epsilon, \diamond\})^* \to (\Sigma \cup \{\diamond\})^*$ fixes every letter of $\Sigma \cup \{\diamond\}$ and deletes $\epsilon$.

It asks whether two words over $\Sigma \cup \{\epsilon\}$ agree after the padding is erased, with the two written one after the other rather than interleaved. Either side may be empty, including both at once; the separator alone then represents two empty words.

## Depends on

Finite words over an alphabet with a padding symbol outside it, and the homomorphism that erases that symbol.

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 9.
