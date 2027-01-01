# When the barred interval relation is the converse of an interval relation

Let $R$ be one of the twelve [interval relation labels](relation.md) of the Halpern–Shoham logic and let $\bar R$ be its barred counterpart, with $\bar{\bar R}=R$. Fix a linear order $T$ with at least two elements and a [semantics](semantics.md), which chooses strict or weak [endpoint tests](holds.md) for each label separately. Write $I\,R\,J$ if $R$ holds from the interval $I$ to the interval $J$ of $T$ under this choice. Consider the implications, for all intervals $I,J$ of $T$,

$$
(a)\quad I\,R\,J\implies J\,\bar R\,I,\qquad\qquad(b)\quad J\,\bar R\,I\implies I\,R\,J .
$$

1. Let $R$ be none of $A,\bar A$. Then $(a)$ holds if and only if $R$ has the strict tests or $\bar R$ has the weak tests, and $(b)$ holds if and only if $R$ has the weak tests or $\bar R$ has the strict tests. So $\bar R$ is the converse of $R$ if and only if both have the same tests.
2. Let $R$ be $A$ or $\bar A$. Then $(a)$ holds if and only if $\bar R$ has the weak tests, and $(b)$ holds if and only if $R$ has the weak tests. So $\bar R$ is the converse of $R$ if and only if both have the weak tests.

The exception in item 2 comes from the punctual intervals $\langle x,x\rangle$, since $A$ and $\bar A$ test the length of the target interval.

## Depends on

- [Relation](relation.md)
- [Semantics](semantics.md)
- [Holds](holds.md)

## Proof depends on

None.

## Expansion

Compare the conventions for the two semantics and for punctual intervals with the cited article.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909, §2 (not read; unverified): background, for the interval relations and the choice of the tests.

The statement and its proof are derived here.
