# Two unimodular matrices generate a free monoid

The two elementary $2 \times 2$ integer matrices with a single off-diagonal $1$ generate a free monoid of rank two, consisting of all $2 \times 2$ matrices with natural-number entries and determinant $1$.

Let

$$
P = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad Q = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} .
$$

The [monoid morphism](../unimodular-hom.md) $\{a, b\}^* \to \mathrm{SL}(2, \mathbb{Z})$ with $a \mapsto P$ and $b \mapsto Q$ is injective, and its image is the set of matrices in $\mathrm{SL}(2, \mathbb{Z})$ whose four entries are natural numbers. Consequently, for every set $V$ of unknowns, a [word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md) over $\{a, b\}$ with unknowns in $V$ [has a solution](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md) (an assignment of a word over $\{a, b\}$ to each unknown that makes the two sides equal) exactly when the [system of polynomial equations](../word-eq-system.md) obtained by replacing each unknown $x$ by a matrix $\alpha_x$ of four unknowns ranging over $\mathbb{N}$, requiring $\det \alpha_x = 1$ for every $x \in V$, and equating the four entries of the two products has a solution.

## Sources

- Volker Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report Nr. 1998/02, Fakultät Informatik, Universität Stuttgart (1998), https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content; with minor modifications Chapter 12, "Makanin's Algorithm", of M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002), 387–442, https://doi.org/10.1017/CBO9781107326019.013, Section 6 (Notes), which states that the matrices with natural entries and determinant $1$ form a free monoid on these two generators and gives the Diophantine encoding
- Volker Diekert, "More Than 1700 Years of Word Equations", Algebraic Informatics (CAI 2015), LNCS 9270, 22–28 (2015), https://doi.org/10.1007/978-3-319-23021-4_2; read as arXiv:1507.03215v1, https://arxiv.org/abs/1507.03215v1, Section "History"
