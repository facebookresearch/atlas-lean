# Shuffled string equality modulo padding

Let $\Sigma$ be an alphabet and $\epsilon$ a padding symbol outside it, and let $h : (\Sigma \cup \{\epsilon\})^* \to \Sigma^*$ be the erasing homomorphism that fixes every letter of $\Sigma$ and deletes $\epsilon$. *Shuffled string equality modulo padding* is the decision problem

- *given* a word $w = s_1 t_1 s_2 t_2 \cdots s_n t_n$ with $s_i, t_i \in \Sigma \cup \{\epsilon\}$,
- *decide* whether $h(s_1 s_2 \cdots s_n) = h(t_1 t_2 \cdots t_n)$.

For $n>0$ this is the restriction of shuffled regular-expression equivalence to expressions that use only letters of $\Sigma$, the symbol $\epsilon$ and concatenation, so brackets are unnecessary. It lies in the complexity class L, as two pointers decide it deterministically. We also allow $n=0$, when both sides are empty and agree.

## Depends on

Finite words over an alphabet with a padding symbol outside it, and the homomorphism that erases that symbol.

## Proof depends on

None.

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Definition 7, and Section 5 (the restriction to concatenation and membership in L).
