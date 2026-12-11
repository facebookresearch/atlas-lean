# Linear bound on variable images in shortest regular-ordered solutions

Let $E$ be a word equation $\alpha=\beta$ with two nonempty sides over disjoint alphabets of constants and variables. Assume each variable occurs at most once on each side, and the variables occurring on both sides occur in the same order. Put $n=|\alpha|+|\beta|$.

Let $h$ be any solution of $E$ that minimizes the length of the common word $h(\alpha)=h(\beta)$ among all solutions. Substitutions fix the constants and may map variables to the empty word. Then for every variable $x$ occurring in $\alpha\beta$,

$$
|h(x)|<n.
$$

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Counting variable positions by terminal chains](counting-variable-positions-by-terminal-chains.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, pp. 18:4–5 (solutions, minimality and regular order), and §4, Proposition 17, p. 18:11.
