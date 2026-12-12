# Minors give a Gröbner basis in a diagonal term order

Let $X=(X_{ij})$ be an $m\times n$ matrix of independent variables over a field $K$, and take $1\le t\le\min(m,n)$. Write $I_t\subseteq K[X]$ for the ideal of all $t\times t$ minors. Choose a diagonal term order: for each minor with rows $i_1<\cdots<i_s$ and columns $j_1<\cdots<j_s$, its leading monomial is $X_{i_1j_1}\cdots X_{i_sj_s}$.

In this order the collection of size-$t$ minors is a Gröbner basis of $I_t$. In particular its initial ideal is

$$\operatorname{in}(I_t)=\bigl(\,X_{i_1j_1}\cdots X_{i_tj_t}:i_1<\cdots<i_t,\ j_1<\cdots<j_t\,\bigr).$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)
- [Initial ideal for a monomial order](../initial-ideal.md)

## Proof depends on

- [A standard-bitableau basis of a symbolic determinantal power](standard-products-in-a-symbolic-power.md), in the first symbolic power, for the standard products having a factor of size at least $t$.
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md), for the leading-monomial divisibility criterion.

In the proof of Theorem 5.3, Schensted’s increasing-subsequence result (Theorem 4.8) finds a diagonal of length $t$ dividing the Knuth–Robinson–Schensted image of each such product; Lemma 5.2 turns that divisibility into the Gröbner-basis assertion.

## Expansion

Formalize the diagonal-divisor argument in Sturmfels’s proof as presented by Bruns–Conca, Theorem 5.3 (p. 36).

## Related results

- [Ideal of 2-minors of a matrix](../two-minors-ideal.md)
- [Initial ideals of 2-minors of row-graded linear matrices are square-free](../conca-squarefree-initial-ideal-holds.md)

## Sources

- Sturmfels’s Knuth–Robinson–Schensted proof as presented in Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §5, pp. 35–36, Lemma 5.2 and Theorem 5.3. Remark 5.4 distinguishes this proof from earlier proofs of the Gröbner-basis result. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
