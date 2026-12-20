# Regularity of a hypersurface from higher differentials

Let $k$ be a perfect field. Choose an irreducible polynomial $f\in k[x_1,\ldots,x_s]$ and put $B=k[x_1,\ldots,x_s]/(f)$. Let $M$ be a maximal ideal of $B$ for which the natural map $k\to B/M$ is an isomorphism. Write $R=B_M$ and $\mathfrak m=MR$.

Fix an integer $n\ge 1$. In $R\otimes_k R$ let $I$ be the kernel of the multiplication map $a\otimes b\mapsto ab$. The module of differentials of order $n$ is $\Omega^{(n)}_{R/k}=I/I^{n+1}$, with $r\in R$ acting by multiplication by $r\otimes 1$.

Then $R$ is regular if and only if $\Omega^{(n)}_{R/k}$ is free over $R$ of rank

$$
\binom{s-1+n}{s-1}-1.
$$

## Depends on

- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md) gives the ideals used here: the principal ideal $(f)$, the kernel $I$ and its power $I^{n+1}$.
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) specifies the ideal $M$ of $B$.
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md) specifies the property of $R$ in the conclusion.
- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) specifies the ground-field hypothesis.
- Use [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md) in the multiplicative monoid of the polynomial ring, then take the [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) for the principal ideal $(f)$.
- The localization inverts $B\setminus M$; by [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), its unique maximal ideal is $MR$, and the [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) here is $k$ via the structure map.
- [Module of Kähler differentials](../kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md) gives the first-order case $I/I^2$ of the construction in Definition 1.2 (v2, p. 3).
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) specifies the module condition; the displayed integer is the required size of a basis.

## Proof depends on

- For the forward implication, Barajas and Duarte use [Ideal filtrations and the adic filtration](../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/ideal-filtration.md) for the diagonal ideal: the layers $I^j/I^{j+1}$ enter the exact sequences relating $I/I^{j+1}$ to $I/I^j$, starting from ordinary differentials (proof of Theorem 3.1, v2, p. 9).
- At the given rational point the proof identifies $\Omega^{(n)}_{R/k}\otimes_R k$ with $\mathfrak m/\mathfrak m^{n+1}$; [Cotangent Space Equiv Tensor Kaehler](../conormal-modules-and-cotangent-complexes/conormal-module-of-an-ideal/cotangent-space-equiv-tensor-kaehler.md) describes only the case $n=1$.
- Lemma 3.2 (v2, p. 10) converts the specified dimension of $\mathfrak m/\mathfrak m^{n+1}$ into $\dim_k(\mathfrak m/\mathfrak m^2)=s-1=\dim R$, the cotangent-space test for a [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md).

## Expansion

Formalize the order-$n$ module with its first-factor action and prove both implications with the stated residue field and rank.

## Sources

- Paul Barajas and Daniel Duarte, [*On the module of differentials of order $n$ of hypersurfaces*](https://doi.org/10.1016/j.jpaa.2019.05.020), *Journal of Pure and Applied Algebra* **224** (2020), no. 2, 536–550. Locators for [arXiv:1808.02099v2](https://arxiv.org/abs/1808.02099v2): diagonal ideal, module action and Definition 1.2, p. 3; local hypotheses, Theorem 3.1 and its proof, p. 9; Lemma 3.2, p. 10.
