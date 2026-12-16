# Polynomial generators for the constants of the Nowicki derivation

Let $K$ be a field of characteristic zero and $n\ge1$. In the polynomial ring $R=K[x_1,\ldots,x_n,y_1,\ldots,y_n]$, let $\Delta$ be the $K$-linear derivation specified on each pair of variables by

$$
\Delta(x_i)=0,\qquad \Delta(y_i)=x_i\qquad(1\le i\le n).
$$

For $1\le i<j\le n$, put $u_{ij}=x_i y_j-x_j y_i$. Then the algebra of constants, consisting of the polynomials $f\in R$ with $\Delta(f)=0$, is the $K$-subalgebra

$$
\ker\Delta=K[x_1,\ldots,x_n,\ u_{ij}\ (1\le i<j\le n)].
$$

When $n=1$ there are no determinants and the kernel is $K[x_1]$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md), with characteristic zero: no positive integer multiple of $1_K$ vanishes.
- The multivariate polynomial algebra (`MvPolynomial`), the Leibniz rule for a `Derivation`, and the formal partial derivatives (`MvPolynomial.pderiv`), for the operator $\Delta=\sum_{i=1}^n x_i\,\partial/\partial y_i$ in the authors' two-variable block convention.
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the meaning of generation: the right-hand side is the smallest $K$-subalgebra of $R$ containing the listed elements.

## Proof depends on

- Drensky–Makar-Limanov, §1, p. 3: the substitutions $\varphi_\alpha$ replacing the last variable pair by matching linear combinations of the preceding pairs commute with $\Delta$. Lemma 1 and Corollary 2 give the divisibility or vanishing conclusion when all those substitutions vanish.
- Drensky–Makar-Limanov, proof of Theorem 3, pp. 4–5: the grading by the two variable families and the degree in the last pair allow induction. When a substitution is nonzero, the leading coefficient in the last $y$ variable is a constant for the smaller derivation; the determinant generators reduce the remaining last-pair degree. The proof treats $n=1$ and the exceptional divisibility step for $n=2$ separately.

## Expansion

Formalize the equality of subalgebras: verify that the listed polynomials are killed by $\Delta$, then prove that they generate every element of its kernel. The statement is about generation, not a free polynomial presentation.

## Sources

- Vesselin Drensky and Leonid Makar-Limanov, [*The conjecture of Nowicki on Weitzenböck derivations of polynomial algebras*](https://doi.org/10.1142/S0219498809003217), *Journal of Algebra and Its Applications* **8** (2009), no. 1, 41–51. Locators refer to [arXiv:0804.2933v1](https://arxiv.org/abs/0804.2933v1): field and constants, p. 1; block convention and historical credit, p. 2; Theorem 3, p. 3; proof, pp. 4–5. The authors give an elementary proof of Nowicki's conjecture and credit earlier proofs to Khoury and Derksen.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [multivariate polynomials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L79), [derivations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L47) and [polynomial partial derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean#L60), for the ambient objects.
