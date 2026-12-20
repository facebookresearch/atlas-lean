# Popping makes the selected pairs noncrossing

Fix a partition of the letter alphabet into $L$ and $R$. The procedure `Pop` is sound: no choice of guesses turns an unsatisfiable word equation into a satisfiable one.

For every solution $S$ of $U=V$ that assigns nonempty words to the occurring variables, there are guesses producing $U'=V'$ and a solution $S'$ with $S'(U')=S(U)$ such that **every** pair $ab$ with $a\in L$ and $b\in R$ is noncrossing in $U'=V'$ with respect to $S'$. Each occurrence on either evaluated side is explicit or lies inside a single variable image.

The guesses follow $S$: `Pop` moves the first letter of a variable image out to the left if it belongs to $R$, and moves the last letter out to the right if it belongs to $L$. A variable whose remaining image is empty is removed.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](recompression-operations-are-sound.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, Algorithm 3 and Lemma 5.
