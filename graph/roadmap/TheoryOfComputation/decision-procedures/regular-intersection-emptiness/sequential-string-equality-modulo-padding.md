# Sequential string equality modulo padding

Let $\Sigma$ be an alphabet, $\epsilon$ a padding symbol outside it and $\diamond$ a separator outside both, written $\$$ in the source. *Sequential string equality modulo padding* is the decision problem

- *given* a word $w = s_1 s_2 \cdots s_n \diamond t_1 t_2 \cdots t_{n'}$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$,
- *decide* whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_{n'})$, where $h : (\Sigma \cup \{\epsilon, \diamond\})^* \to (\Sigma \cup \{\diamond\})^*$ fixes every letter of $\Sigma \cup \{\diamond\}$ and deletes $\epsilon$.

It asks the same question as the shuffled problem, with the two words written one after the other instead of interleaved.

## Depends on

- [Shuffled string equality modulo padding](shuffled-string-equality-modulo-padding.md)

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 9.
