# The omitted row of a relative g-vector matrix detects cluster membership

**Lemma (Cao–Li, Lemma 5.2).** Work in a rank-$n$ skew-symmetrizable cluster algebra with principal coefficients at a reference seed with cluster $\mathbf u=(u_1,\ldots,u_n)$. Thus the coefficients at that seed are the generators $y_1,\ldots,y_n$ of the tropical semifield, in which auxiliary addition takes the componentwise minimum of the generator exponents. The $g$-vector of a cluster variable is its degree for the $\mathbb Z^n$-grading given by $\deg(u_j)=e_j$ and $\deg(y_j)=-b_j$, where $e_j$ is the $j$th standard basis vector and $b_j$ is the $j$th column of the reference exchange matrix. For an ordered cluster $\mathbf w$, write $G_{\mathbf w}$ for the matrix of its $g$-vectors in column order.

Fix a position $k$ and let $I=\{1,\ldots,n\}\setminus\{k\}$. Let $\mathbf z=(z_1,\ldots,z_n)$ and $\mathbf v=(v_1,\ldots,v_n)$ satisfy the $g$-pair conditions along $I$: the cluster $\mathbf v$ is reached from $\mathbf u$ by mutations only in $I$, and every cluster monomial in $\mathbf z$ has the same $g$-vector on the coordinates in $I$ as some cluster monomial in $\mathbf v$ using only positions in $I$. Here a cluster monomial is a product of cluster variables from one cluster with nonnegative integer exponents; its $g$-vector is the sum of their $g$-vectors counted with those exponents.

Set $R=G_{\mathbf v}^{-1}G_{\mathbf z}$; the inverse exists over $\mathbb Z$ by Theorem 3.1(ii). Let $\delta_i$ be the negative of the least exponent of $v_k$ in the Laurent expansion of $z_i$ in $\mathbf v$. Every entry of $R$ outside row $k$ is nonnegative. In row $k$:

- $R_{ki}>0$ if and only if $\delta_i=-1$, if and only if $z_i=v_k$.
- $R_{ki}=0$ if and only if $\delta_i=0$, if and only if $z_i$ is in $\mathbf v$ and $z_i\ne v_k$.
- $R_{ki}<0$ if and only if $\delta_i>0$, if and only if $z_i$ is not in $\mathbf v$.

For the negative case, the proof uses the Laurent monomial whose exponent vector is column $i$ of $R$. That monomial occurs in the expansion, so its negative exponent at position $k$ forces the least exponent there to be negative as well.

## Depends on

- [Cluster variables of a seed pattern](../cluster-variables.md), for the variables in the two clusters.
- [Iterated seed mutation](../mutate-seq.md), for reaching the second cluster without mutating in direction $k$.
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the exponent test.

## Sources

- P. Cao and F. Li, [*The enough $g$-pairs property and denominator vectors of cluster algebras*](https://doi.org/10.1007/s00208-020-02033-1), *Mathematische Annalen* **377** (2020), nos. 3–4, 1547–1572. [arXiv:1803.05281v2](https://arxiv.org/pdf/1803.05281v2), §2.1, pp. 3–5 (tropical coefficients, cluster monomials, and the grading); §2.2, p. 5 (least exponents); Theorem 3.1, pp. 6–7 (the distinguished Laurent monomial and invertibility); §4.2, Definitions 4.4 and 4.5, p. 10 (restricted mutation sequences, $g$-pairs along $I$, and the enough $g$-pairs property); Lemma 5.2 and its proof, pp. 13–14.
