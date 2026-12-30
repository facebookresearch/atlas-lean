# Substituting part of a minimal solution into a word equation

Let $\alpha=\beta$ be a word equation over an alphabet $A$ of constants and a set $X$ of variables, and let $h$ be a [solution](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md), where variables may be mapped to the empty word. Let $Y\subseteq X$ be any set of variables, and let $\alpha'$ and $\beta'$ be the words that result from $\alpha$ and $\beta$ when every occurrence of a variable $x\in Y$ is replaced by the word $h(x)$. The variables of the equation $\alpha'=\beta'$ are those of $\alpha\beta$ that are not in $Y$.

1. For a substitution $g:X\to A^*$ let $\hat g$ be the substitution that is equal to $h$ on $Y$ and to $g$ on $X\setminus Y$. Then $g$ solves $\alpha'=\beta'$ if and only if $\hat g$ solves $\alpha=\beta$, and $g(\alpha')=\hat g(\alpha)$ in any case.
2. In particular $h$ solves $\alpha'=\beta'$, with the same solution word $h(\alpha')=h(\alpha)$.
3. If $h$ is a [minimal solution](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md) of $\alpha=\beta$, then $h$ is a minimal solution of $\alpha'=\beta'$.

The equation $\alpha'=\beta'$ depends on $h$, and its length can be much larger than that of $\alpha=\beta$.

## Depends on

- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Minimal solution of a word equation](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md)

## Proof depends on

None.

## Expansion

- Source check: compare with the proof of Proposition 2 in the source below, where the variables that occur only once are replaced.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Proposition 2 (not read; unverified), for the case of the once-occurring variables. The statement for any set of variables is derived here.
