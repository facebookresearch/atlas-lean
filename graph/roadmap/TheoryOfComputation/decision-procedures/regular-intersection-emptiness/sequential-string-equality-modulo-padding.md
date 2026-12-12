# Sequential string equality modulo padding

The words $s \diamond t$ with a single separator $\diamond$ such that $s$ and $t$ spell the same word once the padding symbol $\epsilon$ is erased.

Let $\Sigma$ be an alphabet and $\epsilon$ and $\diamond$ two distinct symbols not in $\Sigma$, a padding symbol (a letter, not the empty word $\varepsilon$) and a separator, here $\diamond$ for the source's dollar sign. Let $h : (\Sigma \cup \{\epsilon\})^* \to \Sigma^*$ be the monoid homomorphism with $h(a) = a$ for $a \in \Sigma$ and $h(\epsilon) = \varepsilon$. *Sequential string equality modulo padding* over $\Sigma$, written $\mathsf{Sequential}{\equiv_{\mathsf{String}^\epsilon}}$, is the language of the words

$$
w = s_1 s_2 \cdots s_n \diamond t_1 t_2 \cdots t_{n'} \qquad (n, n' \ge 0,\ s_i, t_j \in \Sigma \cup \{\epsilon\})
$$

over $\Sigma \cup \{\epsilon, \diamond\}$ such that $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_{n'})$. Each of its words contains exactly one $\diamond$; the two sides may have different lengths.

## Depends on

None.

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Section 5, Definition 9.
