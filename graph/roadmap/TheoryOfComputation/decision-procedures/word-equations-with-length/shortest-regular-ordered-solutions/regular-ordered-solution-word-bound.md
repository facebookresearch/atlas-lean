# Quadratic bound on the shortest regular-ordered solution word

Let $\alpha=\beta$ be a word equation with nonempty sides. Each variable occurs at most once per side, and the variables shared by the two sides occur in the same order. Let $h$ be a solution minimizing $|h(\alpha)|$ among all solutions, including those with empty variable images; constants are fixed.

For $n=|\alpha|+|\beta|$, the length of the common solution word $h(\alpha)=h(\beta)$ is $O(n^2)$, uniformly over these equations. The bound concerns the evaluated word, not the image of just one variable.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Linear bound on variable images in shortest regular-ordered solutions](regular-ordered-variable-image-bound.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, pp. 18:4–5 (the length of a solution and regular order), and §4, p. 18:11, paragraph between Proposition 17 and Theorem 18 (the quadratic bound).
