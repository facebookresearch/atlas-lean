# Cutting prefixes and suffixes makes blocks noncrossing

The procedure `CutPrefSuff` is sound: no choice of guesses turns an unsatisfiable word equation into a satisfiable one. Let $S$ be a solution of $U=V$, nonempty on every occurring variable $X$. Guess the maximal initial run $a_X^{\ell_X}$ of $S(X)$ and its maximal final run $b_X^{r_X}$. If the image is a single run, take the whole run as the prefix and no suffix ($r_X=0$).

Move the guessed prefix to the left of every $X$ and the suffix to its right. The residual word is the new variable image; remove $X$ if it is empty. For these guesses the resulting equation $U'=V'$ has a solution $S'$ with $S'(U')=S(U)$ and **no crossing block**: on either evaluated side every maximal run is explicit or contained in a single variable image.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](recompression-operations-are-sound.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, Algorithm 5 (including the single-run convention) and Lemma 7 with its proof.
