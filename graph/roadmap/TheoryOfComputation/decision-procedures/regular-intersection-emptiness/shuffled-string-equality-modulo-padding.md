# Shuffled string equality modulo padding

The words $s_1 t_1 s_2 t_2 \cdots s_n t_n$ over $\Sigma \cup \{\epsilon\}$ whose odd positions and whose even positions spell the same word once the padding symbol $\epsilon$ is erased.

Let $\Sigma$ be an alphabet and $\epsilon$ a padding symbol not in $\Sigma$ (a letter, not the empty word $\varepsilon$), and let $h : (\Sigma \cup \{\epsilon\})^* \to \Sigma^*$ be the monoid homomorphism with $h(a) = a$ for $a \in \Sigma$ and $h(\epsilon) = \varepsilon$, which erases the padding symbols. *Shuffled string equality modulo padding* over $\Sigma$, written $\mathsf{Shuffled}{\equiv_{\mathsf{String}^\epsilon}}$, is the language of the words

$$
w = s_1 t_1 s_2 t_2 \cdots s_n t_n \qquad (n \ge 0,\ s_i, t_i \in \Sigma \cup \{\epsilon\})
$$

such that $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_n)$. The empty word ($n = 0$) belongs to it, and no word of odd length does. Its *unary* version, $\mathsf{Unary\text{-}Shuffled}{\equiv_{\mathsf{String}^\epsilon}}$, is the same language for an alphabet $\Sigma$ with exactly one letter.

## Depends on

None.

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Section 5, Definition 7 and, for the unary version, Definition 8. The source writes the instances as $s_1 t_1 \cdots s_n t_n$ without saying whether $n = 0$ is allowed; the empty word is included here.
