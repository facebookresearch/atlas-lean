# Implicit function theorem for one commutator equation over a free group

Let $F$ be the free group on a finite set, and let $d\in F$ with $d\ne 1$. Write $[x,y]=xyx^{-1}y^{-1}$. Let $T(x,y,z)=1$ be an equation with constants in $F$, in two letters $x$, $y$ and a family $z=(z_i)_{i\in I}$ of unknowns, where $I$ is any set.

Suppose that for all $x,y\in F$ with $[x,y]\,d=1$ there are $z_i\in F$ with $T(x,y,z)=1$. Then there are words $P_i$, one for each $i\in I$, in the constants and the letters $x$, $y$, such that

$$
T\bigl(x,y,(P_i(x,y))_{i\in I}\bigr)=1\quad\text{for all } x,y\in F \text{ with } [x,y]\,d=1.
$$

The word $[x,y]\,d$ is the standard quadratic word with one handle and without conjugated coefficients. For the convention $[x,y]=x^{-1}y^{-1}xy$, replace $x$ and $y$ by their inverses.

If $[x,y]\,d=1$ has no solution in $F$, for instance when $F$ has rank at most one, then the hypothesis on $T$ holds for every $T$, and the conclusion says nothing.

## Sources

O. Kharlampovich and A. Myasnikov, "Implicit function theorem over free groups", J. Algebra 290 (2005), gave the first proof of the implicit function theorem over free groups: Theorem 3 treats the regular standard quadratic equations (Definition 6), and Theorem 9 the orientable ones with one handle. Only the special case of one commutator equation is formalized here, with no claim of independence or priority.
