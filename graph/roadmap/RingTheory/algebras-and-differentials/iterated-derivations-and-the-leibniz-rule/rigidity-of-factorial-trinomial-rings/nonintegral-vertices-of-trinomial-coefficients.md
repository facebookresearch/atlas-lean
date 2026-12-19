# Nonintegral vertices of the three trinomial coefficients

**Lemma (Arzhantsev, §4, p. 7, using Proposition 1 and Remark 1).** Let $K$ be an algebraically closed field of characteristic zero, and let a trinomial in three disjoint nonempty blocks of variables define a factorial hypersurface over $K$. Assume that the trinomial has no linear term. Write $n$ for the total number of variables and $\ell_{ij}$ for the positive integer exponent of the $j$-th variable in block $i$. Take $v_0=(-1,-1)$, $v_1=(1,0)$, and $v_2=(0,1)$, and let $L:\mathbb Z^n\to\mathbb Z^2$ send the standard basis vector $e_{ij}$ to $\ell_{ij}v_i$. Put $N=\ker L$. Under these hypotheses $L$ is surjective; choose a lattice retraction $S:\mathbb Z^n\to N$, meaning that $S$ is the identity on $N$.

Write $L_{\mathbb Q}$ and $S_{\mathbb Q}$ for the rational extensions. The three polyhedra from Proposition 1 are

$$
\Delta_i=S_{\mathbb Q}\bigl(\mathbb Q_{\ge 0}^n\cap L_{\mathbb Q}^{-1}(v_i)\bigr),\qquad i=0,1,2.
$$

If every $\ell_{ij}\ge 2$, then none of $\Delta_0,\Delta_1,\Delta_2$ has a vertex in $N$.

Remark 1 identifies the vertices of $\Delta_i$ as the images under $S_{\mathbb Q}$ of the vectors $e_{ij}/\ell_{ij}$ in block $i$. Such a vector is not integral, but its $L_{\mathbb Q}$-image is $v_i$, which is integral. Since $L\oplus S$ is a lattice isomorphism, its $S_{\mathbb Q}$-image cannot be integral as well.

## Depends on

- [Lattice grading of a trinomial ring](lattice-grading-of-a-trinomial-ring.md) specifies the lattice map $L$ and its kernel $N$.

## Sources

- Ivan Arzhantsev, *On rigidity of factorial trinomial hypersurfaces*, *International Journal of Algebra and Computation* **26** (2016), no. 5, 1061–1070, DOI `10.1142/S0218196716500442`; [arXiv:1601.02251v3](https://arxiv.org/abs/1601.02251v3), §1, p. 2 for the no-linear-term assumption and factoriality criterion; §3, p. 6 for surjectivity, Proposition 1 and Remark 1; §4, p. 7 for the lattice argument.
