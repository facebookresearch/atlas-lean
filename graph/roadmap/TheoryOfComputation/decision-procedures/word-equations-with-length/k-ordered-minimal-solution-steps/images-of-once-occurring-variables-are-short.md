# In a minimal solution of a quadratic equation the once-occurring variables have short images

Let $\alpha=\beta$ be a [quadratic word equation](../restricted-classes-of-word-equations.md) over an alphabet $A$ of constants, and let $h$ be a [minimal solution](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md), where variables may be mapped to the empty word. Let $U$ be the set of the variables that occur exactly once in $\alpha\beta$, and let $c$ be the number of occurrences of constants in $\alpha\beta$. Then

$$
\sum_{x\in U}|h(x)|\le c .
$$

Equality can hold for every value of $c$. The hypothesis that the equation is quadratic cannot be dropped: if $A$ has at least two letters, then without it no bound for the sum by a function of $c$ alone holds, already for $c=3$ and equations with two variables.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Minimal solution of a word equation](../minimal-solutions-of-regular-ordered-equations/minimal-solution-of-a-word-equation.md)

## Proof depends on

- [Equivalent positions of a solution](../minimal-solutions-of-regular-ordered-equations/equivalent-positions-of-a-solution.md)
- [Every class of positions of a minimal solution contains a constant](../minimal-solutions-of-regular-ordered-equations/every-class-of-positions-contains-a-constant.md)

## Expansion

- Source check: compare with the proof of Proposition 2 in the source below.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Proposition 2 (not read; unverified), for the removal of once-occurring variables, for which this bound is used. The bound and the two statements on its sharpness are derived here.
