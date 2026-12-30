# A variable that overlaps its shifted copy can be shortened

If the images of the two occurrences of a variable overlap in the solution word, some letters of the image can be removed.

Let $\alpha=\beta$ be a word equation and let $x$ be a variable that occurs exactly once in $\alpha$ and exactly once in $\beta$, say $\alpha=\alpha_1x\alpha_2$ and $\beta=\beta_1x\beta_2$. Let $h$ be a [solution](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md) and let $t=\bigl||h(\alpha_1)|-|h(\beta_1)|\bigr|$ be the shift between the two images of $x$.

1. If $t=0$, then changing $h(x)$ to the empty word gives a solution.
2. If $0<t\le|h(x)|$, then removing the first $t$ letters of $h(x)$ gives a solution.

Consequently, if $h$ is [minimal](minimal-solution-of-a-word-equation.md), then $h(x)$ is empty or $|h(x)|<t$. The other variables may occur any number of times.

## Depends on

- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Minimal solution of a word equation](minimal-solution-of-a-word-equation.md)

## Proof depends on

None.

## Expansion

The result is derived here. A good expansion starts by comparing it with the lemma on sequences of positions with similar halves in the source, Section 4, Lemma 14 (not read; unverified).
It then has a page for each of the two cases, $t=0$ and $0<t\le|h(x)|$.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 2, for the definitions (not read; unverified). The result is derived here.
