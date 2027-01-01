# Reducing a quadratic word equation to one in which every variable occurs twice

Let $\alpha=\beta$ be a [quadratic word equation](../restricted-classes-of-word-equations.md) of length $n=|\alpha\beta|\ge1$, and let $h$ be a [minimal solution](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md), where variables may be mapped to the empty word. Replace in $\alpha$ and in $\beta$ every variable $x$ that occurs exactly once in $\alpha\beta$ by the word $h(x)$. The resulting equation $\alpha'=\beta'$ has these properties:

1. Its variables are the variables that occur twice in $\alpha\beta$, and each of them occurs exactly twice in $\alpha'\beta'$.
2. $h$ is a minimal solution of $\alpha'=\beta'$, and $h(\alpha')=h(\alpha)$. So the two equations have minimal solutions of the same length.
3. If $v$ is the number of variables in $\alpha\beta$, then $|\alpha'\beta'|\le2(n-v)$. In every case $|\alpha'\beta'|<2n$.
4. If $\alpha=\beta$ is [$k$-ordered](../k-ordered-quadratic-word-equations.md), then so is $\alpha'=\beta'$. If $\alpha=\beta$ is regular-ordered, then $\alpha'=\beta'$ is strictly regular-ordered.

So a bound for the length of minimal solutions that is linear in the length of the equation has to be proved only for quadratic equations in which every variable occurs twice.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [$k$-ordered quadratic word equations](../k-ordered-quadratic-word-equations.md)
- [Minimal solution of a word equation](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md)

## Proof depends on

- [Substituting part of a minimal solution into a word equation](substituting-part-of-a-minimal-solution.md), for item 2
- [In a minimal solution of a quadratic equation the once-occurring variables have short images](images-of-once-occurring-variables-are-short.md), for item 3

## Expansion

- Source check: compare with the exact statement of Proposition 2 in the source below, in particular the bound for the length and the convention on empty sides.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 2 (solution length and minimality) and Proposition 2 (removing once-occurring variables) (not read; unverified). The statement in this form and its proof are derived here.
