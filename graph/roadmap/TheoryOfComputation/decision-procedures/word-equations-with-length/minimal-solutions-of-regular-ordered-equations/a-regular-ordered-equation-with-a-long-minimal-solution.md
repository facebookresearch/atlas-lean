# A regular-ordered equation with a long minimal solution

The linear bound on the images of the variables is optimal up to a constant factor.

Let $A$ be an alphabet that contains three different letters $a,b,c$, let $w\in\{a,b\}^*$ and let $x$ be a variable. The regular-ordered equation

$$
wcx=xcw
$$

has length $n=2|w|+4$, and its only [minimal solution](minimal-solution-of-a-word-equation.md) maps $x$ to $w$. So the image of $x$ in the minimal solution has length $(n-4)/2$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Minimal solution of a word equation](minimal-solution-of-a-word-equation.md)

## Proof depends on

None.

## Related topics

- [Minimal solutions of regular-ordered equations are short](regular-ordered-minimal-solutions-are-short.md): the upper bound.

## Expansion

A good expansion starts by checking the equation against the source at the locator below, and by comparing the length $(n-4)/2$ with the one that is given there. What remains is
to show that no solution is shorter and that no other solution has the same length.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 4, the paragraph after Proposition 17, for the equation and its minimal solution (not read; unverified). The length $(n-4)/2$ is computed here from $n=2|w|+4$.
