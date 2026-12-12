# Levi's method preserves regular-orderedness

Rewriting a regular-ordered word equation by one step of Levi's method gives a regular-ordered equation.

Let $E$ be a regular-ordered word equation over an alphabet of constants, and let $E \Rightarrow E'$ be a step of [Levi's method](counter-system-of-a-quadratic-word-equation.md). Then $E'$ is regular-ordered.

Lin and Majumdar state this for regular-oriented equations. A regular equation is oriented exactly when it is [regular-ordered](../restricted-classes-of-word-equations.md).

## Depends on

- [Counter system of a quadratic word equation](counter-system-of-a-quadratic-word-equation.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Expansion

Every rule keeps the equation regular, and erasing a variable or cancelling a common leading symbol cannot create an inversion. For the substitution rules (P2)–(P4), let $E$ be $\alpha w_1 = \beta w_2$ with $\alpha \ne \beta$, and let $E'$ be $w_1[\alpha\beta/\beta] = \beta\, w_2[\alpha\beta/\beta]$; the other case is symmetric, and $\beta$ is a variable $y$. If $y$ does not occur in $w_1$, the order of the variables is unchanged. Otherwise $w_1 = u y v$, and the left side of $E'$ is $u \alpha y v$. If $\alpha$ is a constant, the old order still works. If $\alpha$ is a variable, it occurs nowhere else in $E$: an occurrence in $w_2$ would make $\alpha$ precede $y$ on the left side of $E$ and follow it on the right side, an inversion. So $\alpha$ occurs once in $E'$ and creates no inversion.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 5.3 (regular and oriented equations) and Lemma 5.5 with its proof.
