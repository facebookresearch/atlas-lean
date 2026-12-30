# Continuous automorphisms of the one-variable perfect power series ring over a field

Let $k$ be a perfect field of characteristic $p>0$. Give $S=k[[t]]$ its $t$-adic topology. Inside a ring with compatible roots $(t^{1/p^{m+1}})^p=t^{1/p^m}$, put

$$
A=\bigcup_{m\ge0}k[t^{1/p^m}],\qquad S'=\varprojlim_{N\ge1} A/(t^N).
$$

Thus $S'$ is the $t$-adic completion of $A$. Its series have exponents in $\mathbb Z[1/p]_{\ge0}$, and only finitely many nonzero coefficients at exponents below any given bound. Both automorphism groups below consist of continuous $k$-algebra automorphisms with continuous inverses.

An ordinary invertible substitution $s_u$ on $S$ sends $t$ to $u(t)\in tk[[t]]$ with nonzero coefficient of $t$. Its extension $\widetilde{s}_u$ sends $t^{1/p^m}$ to the unique $p^m$th root of $u$ in $S'$. Equivalently, formula (1) sends a series $\sum_i c_i t^i$ to $\sum_i c_i u^i$, using these roots for fractional exponents. Define $\sigma$ on $S'$ by fixing the coefficients in $k$ and multiplying every exponent by $p$; its inverse divides exponents by $p$. In particular $\sigma(t)=t^p$, but $\sigma$ does not raise the coefficients to their $p$th powers.

**Theorem (perfect-field case of Kedlaya’s Theorem 1).** Each continuous $k$-algebra automorphism of $S'$ has exactly one expression $\widetilde{s}_u\circ\sigma^n$, where $s_u$ is an ordinary invertible substitution and $n\in\mathbb Z$. In group notation the isomorphism is

$$
\operatorname{Aut}^{\mathrm{cts}}_k(S)\rtimes\mathbb Z\ \longrightarrow\ \operatorname{Aut}^{\mathrm{cts}}_k(S'),\qquad (s_u,n)\longmapsto\widetilde{s}_u\circ\sigma^n.
$$

The action of $n$ on the extended ordinary subgroup is conjugation by $\sigma^n$.

## Depends on

- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) specifies the hypothesis on $k$.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the rings $k[t^{1/p^m}]$ whose union is $A$.
- [Frobenius on a perfect field is bijective](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-implies-bijective-frobenius.md) gives the unique coefficient roots used together with division of exponents by $p$.
- [Ideal filtrations and the adic filtration](../../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/ideal-filtration.md) specifies the powers of $(t)$; [The adic completion of a module as compatible residues](../../../local-rings/adic-and-derived-completion/adic-completion/functoriality-of-adic-completions/completed-module-as-compatible-residues.md) constructs the completion $S'$ of $A$ as the inverse limit of the quotients $A/(t^N)$, here for a ring as a module over itself.
- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) specifies the group law for the normal substitution subgroup and the acting copy of $\mathbb Z$.

## Proof depends on

- Formula (1) extends ordinary substitutions by taking the compatible roots of their images of $t$ and then passing to the completion; extending an inverse substitution gives the inverse on $S'$.
- Over a field the least exponent of a substituted nonzero series of positive order is the product of the two orders, so an automorphism and its inverse have reciprocal orders in $\mathbb Z[1/p]_{>0}$, determining the power of $p$ to remove.
- After normalization to order one, the denominator estimates in §2 isolate an exponent different from one with a unique nonzero coefficient contribution if an inverse pair has nonintegral exponents, contradicting that its composition sends $t$ to $t$.

## Expansion

Formalize the extension on fractional monomials and the order argument that recovers the integer $n$, then prove the normalized substitution is ordinary.

## Related results

- [Unit slices characterize algebraic Hahn series in positive characteristic](https://github.com/facebookresearch/atlas-lean/blob/fe9d37e234341e881f7230d67ecd3cd28accdc89/graph/roadmap/FieldTheory/extensions-and-closure/puiseux-s-theorem/algebraicity-by-unit-slices/kedlaya-slice-criterion.md) tests algebraicity of elements of a Hahn field, not invertibility of substitutions on this completion.

## Sources

- Kiran S. Kedlaya, *Automorphisms of perfect power series rings*, *Journal of Algebra* **511** (2018), 358–363. DOI: `10.1016/j.jalgebra.2018.05.035`; Zbl 1396.13018. Locators for [arXiv:1602.09051v3](https://arxiv.org/pdf/1602.09051v3): the completed ring and substitution (1) on p. 1; Theorem 1 on p. 2, used here over a perfect field; the order and coefficient arguments in §2 on pp. 3–4.
