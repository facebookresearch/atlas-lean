# Minimal solutions of regular-ordered equations are short

In a shortest solution of a regular-ordered word equation of length $n$, every variable is mapped to a word of length less than $n$, so shortest solutions have length $O(n^2)$.

Let $\alpha=\beta$ be a [regular-ordered word equation](../restricted-classes-of-word-equations.md) with $\alpha$ and $\beta$ nonempty, and let $n=|\alpha\beta|$. If $h$ is a [minimal solution](minimal-solution-of-a-word-equation.md), then

$$
|h(x)|<n\quad\text{for every variable }x\text{ that occurs in }\alpha\beta,
$$

and consequently $|h(\alpha)|\le n^2$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Minimal solution of a word equation](minimal-solution-of-a-word-equation.md)

## Proof depends on

- [Positions inside one variable are inequivalent in a minimal solution](positions-inside-one-variable-are-inequivalent.md)
- [Every class of positions of a minimal solution contains a constant](every-class-of-positions-contains-a-constant.md)

## Expansion

A good expansion starts by checking the statement against the source at the locator below, with its convention on empty sides and on the variables that occur. With the
pages listed above, what remains is the count that gives the bound on the images, and the sum over the symbols of one side.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 4, Proposition 17, and the paragraph after it for the length $O(n^2)$ of minimal solutions (not read; unverified). The proof from the two lemmas listed above is derived here.
