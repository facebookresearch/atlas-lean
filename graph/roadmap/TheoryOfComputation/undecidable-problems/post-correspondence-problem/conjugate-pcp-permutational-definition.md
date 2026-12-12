# The permutational Post correspondence problem

For an integer $k\geq 1$, write $x\sim_k y$ when there are words $x_1,\ldots,x_k$ and a permutation $\tau$ of $\{1,\ldots,k\}$ such that

$$
x=x_1\cdots x_k
\quad\text{and}\quad
y=x_{\tau(1)}\cdots x_{\tau(k)}.
$$

Let $m,n\geq 1$ be fixed. For finite alphabets $A,B$ and morphisms $g,h:A^*\to B^*$, an *$(m,n)$-permutational PCP solution* is a pair of nonempty words $u,v\in A^+$ such that $u\sim_m v$ and $g(u)\sim_n h(v)$. The $(m,n)$-permutational Post correspondence problem asks whether an input pair $(g,h)$ has such a solution.

For $m=1$, the relation $u\sim_1v$ is equality, and $x\sim_2y$ means that $x$ and $y$ are conjugate. Thus the fixed $(1,2)$ problem is exactly [the conjugate Post correspondence problem](conjugate-pcp-definition.md).

## Depends on

- [The conjugate Post correspondence problem](conjugate-pcp-definition.md)

## Proof depends on

None.

## Remarks

Problem 1.5 of the source prints $u,v\in A^*$. That form is degenerate: $u=v=\epsilon$ solves every instance. The nonempty condition $u,v\in A^+$ above is the corrected form, consistent with the source's conjugate problem and with the nonempty solutions used in Lemma 1.6.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: the relation $\sim_m$ and Problem 1.5 on p. 3, read with the nonempty correction explained above.
