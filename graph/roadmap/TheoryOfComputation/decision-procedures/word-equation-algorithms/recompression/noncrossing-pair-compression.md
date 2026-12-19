# Compression of a noncrossing pair

Let $a$ and $b$ be distinct letters. The procedure `PairCompNCr` replaces each explicit $ab$ on either side of a word equation $U=V$ by a fresh letter $c$. It is sound: it cannot turn an unsatisfiable equation into a satisfiable one.

Let $S$ be a solution, nonempty on the occurring variables. Suppose every occurrence of $ab$ on either evaluated side is explicit (already two consecutive letters of that side) or implicit (inside the image of one variable occurrence). Then the output $U'=V'$ has a solution $S'$ for which $S'(U')$ is $S(U)$ with **every** $ab$ replaced by $c$. The explicit occurrences are replaced in the equation; replacing $ab$ inside each $S(X)$ accounts for the implicit ones.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recompression operations are sound](recompression-operations-are-sound.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §2, Definition 1, Algorithm 1 and the pair case of Lemma 4, including its proof.
