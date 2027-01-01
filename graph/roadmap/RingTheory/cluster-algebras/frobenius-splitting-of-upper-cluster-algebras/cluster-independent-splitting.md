# The Frobenius splitting is independent of the cluster

Let $k$ be a field of characteristic $p>0$. For a domain $R$ inside a field $F$ of characteristic $p$, write $R^{1/p}=\{z\in\overline F:z^p\in R\}$. Under the identification of $r\in R$ with $(r^p)^{1/p}$, Frobenius is the inclusion $R\hookrightarrow R^{1/p}$. A Frobenius splitting is an $R$-linear retraction of this inclusion. Fix such a $k$-linear retraction $s:k^{1/p}\to k$ on the coefficient field.

Take a seed for $F=k(x_1,\ldots,x_n)$: a finite quiver with no loops or directed two-cycles, whose vertices are labelled by the algebraically independent generators $x_1,\ldots,x_n$. Designate vertices as mutable or frozen, with every isolated vertex frozen. Mutation is allowed only at a mutable vertex $i$. Its label changes to $x_i'$ by the exchange relation

$$
 x_i x_i'=\prod_{j\to i}x_j+\prod_{i\to j}x_j,
$$

where the products count arrows with multiplicity. The other labels stay fixed; in the quiver, add an arrow for each two-arrow path through $i$, reverse the arrows incident to $i$, then cancel opposing pairs. Frozen variables are inverted in the authors' convention. For each cluster $\mathbf x$ reached by mutations, including the starting cluster, put $L_{\mathbf x}=k[x_1^{\pm1},\ldots,x_n^{\pm1}]$ in its cluster coordinates. The upper cluster algebra is the intersection $U=\bigcap_{\mathbf x}L_{\mathbf x}$ inside $F$.

On $L_{\mathbf x}^{1/p}$ define the standard splitting additively by its values on rooted Laurent monomials. For $c\in k$, $a\in\mathbb Z^n$ and $\mathbf x^a=\prod_i x_i^{a_i}$, it is

$$
 \phi_{\mathbf x}\big((c\,\mathbf x^a)^{1/p}\big)=
 \begin{cases}
    s(c^{1/p})\,\mathbf x^{a/p}, & a\in p\mathbb Z^n,\\
    0, & a\notin p\mathbb Z^n.
 \end{cases}
$$

**Theorem.** For every cluster $\mathbf x$, $\phi_{\mathbf x}$ maps $U^{1/p}$ into $U$. Its restriction is a $U$-linear retraction $U^{1/p}\to U$, and the restrictions from all clusters agree. The coefficient splitting $s$ is held fixed when comparing clusters.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md) is the structure of the coefficient field $k$ and of the ambient field $F$.
- [Domain](../../../Algebra/rings-and-fields/domain.md) is the hypothesis on $R$.
- [Frobenius pushforward](../../../AlgebraicGeometry/birational-geometry/singularities-of-pairs/frobenius-traces-and-test-ideals/fpure-multiplicity-bound-aimalgebraic-geometry-p/frobenius-pushforward.md) is the $R$-module $R^{1/p}$; the subring of $p$-th roots in $\overline F$ used here is canonically isomorphic to it as an $R$-module.
- [Linear map](../../../Algebra/modules/linear-map.md) gives the $R$-, $k$- and $U$-linear retractions.
- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) describes which clusters supply the coordinates; §§2.1–2.2 of the source specify the frozen vertices and the exchange rule over $k$.
- [Laurent polynomials](../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md) gives the integer-exponent monomials in each $L_{\mathbf x}$ over the given field.
- Definition 3.1 and Example 3.3 (v1, pp. 7–8) give the module retraction convention and the coefficient rule for the standard splitting.

## Proof depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md) extends the $L_{\mathbf x}$-linear splitting to an $F$-linear map $F^{1/p}\to F$ by inverting nonzero elements (v1, p. 9).
- For one exchange, the numerator $x_i x_i'$ does not involve $x_i$, so the extended map kills monomials whose $x_i'$-exponent is not divisible by $p$ and otherwise factors off the corresponding integral power of $x_i'$ (v1, pp. 9–10).
- Agreement across each mutation gives one map on the field that preserves every Laurent chart in the sense $\phi(L_{\mathbf x}^{1/p})\subseteq L_{\mathbf x}$, hence takes $U^{1/p}$ into the intersection $U$ (v1, p. 10).

## Expansion

Formalize the standard monomial splitting with a fixed splitting on scalars, and prove that it restricts to the same retraction of the upper cluster algebra in every cluster.

## Sources

- Angélica Benito, Greg Muller, Jenna Rajchgot and Karen E. Smith, [*Singularities of locally acyclic cluster algebras*](https://doi.org/10.2140/ant.2015.9.913), *Algebra & Number Theory* **9** (2015), no. 4, 913–936. Locators refer to [arXiv:1404.4399v1](https://arxiv.org/pdf/1404.4399v1): §§2.1–2.2, pp. 3–4; Definition 3.1, p. 7; Examples 3.2–3.3 and Remark 3.4, p. 8; Theorem 3.7 and its proof, pp. 9–10. On p. 2 the authors acknowledge unpublished work on cluster Frobenius splittings shared by Allen Knutson and David Speyer.
