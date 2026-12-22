# Coprime indices give a Kronecker product up to Smith equivalence

For each positive integer $r$, let $A_r$ be the power-basis matrix of simultaneous reduction from $\mathbb Z[X]/(X^r-1)$ to the factors $\mathbb Z[X]/(\Phi_d)$ for $d\mid r$. For an integer matrix $A$, let $S(A)$ denote its Smith normal form with nonnegative diagonal entries in divisibility order.

If $m,n\ge1$ and $\gcd(m,n)=1$, then

$$S(A_{mn})=S(A_m\otimes A_n),$$

where $\otimes$ is the Kronecker product of integer matrices. The equality is of Smith forms, not of the original matrices in their specified power bases.

## Depends on

- [Reduction modulo all cyclotomic factors over the integers](residues.md)
- [Smith normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md)

## Proof depends on

- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Tensoring distributes over an indexed direct sum](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- Lemma 2.1 identifies the source rings for coprime indices; Lemma 2.2 gives an isomorphism for each pair of cyclotomic factors. For the comparison in Theorem 2.4, the component maps must also be compatible with the source substitution.

## Expansion

Formalize Mahatab–Sampath, Theorem 2.4 (pp. 5–6). On the component indexed by $d_1\mid m$ and $d_2\mid n$, use $X\mapsto t^n$ and $Y\mapsto t^m$ modulo $\Phi_{d_1d_2}(t)$; verify that this gives an integral isomorphism and that the square commutes.

## Related results

- [Kronecker product over a finite set of indices](../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/finset-kron.md)
- [Chinese remainder theorem as an algebra isomorphism](../quotient-inf-alg-equiv-pi-quotient.md)

## Sources

- Kamalakshya Mahatab and Kannappan Sampath, [*Chinese remainder theorem for cyclotomic polynomials in $\mathbb Z[X]$*](https://doi.org/10.1016/j.jalgebra.2015.04.006), *Journal of Algebra* 435 (2015). Locators refer to [arXiv:1401.7696v3](https://arxiv.org/abs/1401.7696v3), the version read: §2, Lemmas 2.1–2.2, pp. 4–5, and Theorem 2.4, pp. 5–6.
