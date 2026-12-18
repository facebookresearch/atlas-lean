# The weak rank principle

The weak rank principle WRank says that for $m>n$, with $m$ arbitrarily larger than $n$, an $m\times m$ matrix $A$ over a field $\mathbb F$ of rank greater than $n$ is not a product $XY$ of an $m\times n$ and an $n\times m$ matrix over $\mathbb F$ ([no factorization below the rank](../../the-weak-rank-principle/not-factorizable-of-lt-rank.md)).

Fix a commutative ring $R$, natural numbers $m,n\ge0$, and an arbitrary matrix $A\in R^{m\times m}$ (the source fixes a field $\mathbb F$, the *expressed field*, and positive integers $m>n$). The *rank principle* $\mathrm{Rank}^m_n(A)$ (the negation of WRank) is the system of the $m^2$ polynomial equations

$$
A_{i,j}-\sum_{k=1}^{n}x_{i,k}\,y_{k,j}=0\qquad(i,j\in[m])
$$

in the $2mn$ variables of $X=(x_{i,k})\in R^{m\times n}$ and $Y=(y_{k,j})\in R^{n\times m}$; it says $XY=A$. Each equation has degree at most $2$. For $n=0$ the sum is empty and the equations say $A=0$; for $m=0$ there are none. When $R$ is a field $\mathbb F$, linear algebra shows that it has no solution over $\mathbb F$ when the rank of $A$ over $\mathbb F$ exceeds $n$ ([no common zero below the rank](../../the-weak-rank-principle/no-common-zero-of-lt-rank.md)), and WRank is the statement of this unsatisfiability. "Weak" refers to the regime where $m$ is arbitrarily larger than $n$, as for the weak pigeonhole principle. The *algebraic encoding* is $\mathrm{Rank}^m_n(A)$ itself.

## Remarks

The source's claims beyond the statement above. "We study this principle as an algebraic generalisation of the weak pigeonhole principle (WPHP), asserting that $m$ pigeons cannot be injected into $n$ holes. As a strengthening of WPHP, it admits proof complexity lower bounds in settings where none are known for WPHP, while still supporting analogous applications." (Abstract.) "Notice that WPHP is (usually) considered in the same regime, namely when $m$ is arbitrarily larger than $n$ [74]. Accordingly, all our lower bounds are expressed in terms of $n$ and are *independent* of $m$." (Section 1, after the boxed statement of WRank.) "For every $i,j \in [m]$, we encode the parity $\sum_{k \in [n]} x_{i,k} y_{k,j} = A_{i,j}$ by exhibiting a perfect matching on the terms $x_{i,k} y_{k,j}$ that evaluate to one (together with an extra point when $A_{i,j} = 1$, added so that the set being matched has even cardinality)." (Section 5.2, before Definition 5.8 of $\mathrm{PMRank}^m_n(A)$.) "To encode the rank formula $XY=A$ as a CNF, extension variables are introduced to sequentially compute all inner products involved. The extension variables for each inner product are arranged in a totally unbalanced binary tree known as a “bamboo”." (Section 5.3, before Definition 5.19 of $\mathrm{BTRank}^m_n(A)$.)

## Expansion

Read the matrix product as the map $g(X,Y)=XY$ from $\mathbb F_2^{2mn}$ to $\mathbb F_2^{m^2}$. The equations of $\mathrm{Rank}^m_n(A)$ assert that $A$ has a preimage under $g$, so their unsatisfiability asserts that $A$ is outside the range of $g$; lower bounds for every $A$ therefore make WRank a *proof complexity generator*, which stretches its input when $m>2n$. WRank subsumes the weak pigeonhole principle and systems of linear equations, which is why it admits lower bounds where those fail. For the strong rank principle ($m=n+1$, and up to $m\le n^2$) size lower bounds for polynomial calculus resolution follow from the pigeonhole principle, but for arbitrary $m$ only degree lower bounds were known; for resolution, weak pigeonhole lower bounds with any number of pigeons are known ([Raz-Razborov](../../resolution-separations-and-supercritical-tradeoffs/weak-php-resolution.md)). The best known upper bound for WRank is a polynomial-size NC$^2$-Frege proof: in strong enough systems WRank follows from the case $A=I$, which follows from the inversion principle, which has [polynomial-size NC$^2$-Frege proofs](nc2-frege-determinant-and-inversion.md).

## Sources

- Michal Garlík, Svyatoslav Gryaznov, Hanlin Ren and Iddo Tzameret, "The Weak Rank Principle: Lower Bounds and Applications", *58th Annual ACM Symposium on Theory of Computing (STOC 2026)*, 2026, https://doi.org/10.1145/3798129.3800735; numbering as in arXiv:2608.08760v1 (Section 1, the weak rank principle; Section 2.1, expressed and ground fields; Section 4.8, the rank principle over a field; Section 5, the rank generator and its stretch; Definition 5.8, $\mathrm{PMRank}^m_n(A)$; Definition 5.19, $\mathrm{BTRank}^m_n(A)$).
