# The straightening law for standard bitableaux

Let $K$ be a [field](../../../../Algebra/rings-and-fields/field.md) and $m,n\ge1$ integers. Let $X=(X_{ij})$ be an $m\times n$ matrix of independent variables and $R=K[X]$ the polynomial ring in the $mn$ variables $X_{ij}$.

A minor of $X$ is the [determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) of a $t\times t$ submatrix $(X_{a_ib_j})$ with strictly increasing row indices $a_1<\dots<a_t$ and column indices $b_1<\dots<b_t$; its size is $t$. By convention the empty minor is $1$.

A bitableau is a product $\Delta=\delta_1\cdots\delta_w$ of minors with non-increasing sizes $|\delta_1|\ge\dots\ge|\delta_w|$. Its shape $|\Delta|$ is the sequence $(|\delta_1|,\dots,|\delta_w|)$; appending empty factors extends the shape by $0$s. The empty product is allowed.

For a minor $\gamma$ of size $t$ with rows $a_1<\dots<a_t$ and columns $b_1<\dots<b_t$, and a minor $\eta$ of size $u$ with rows $c_1<\dots<c_u$ and columns $d_1<\dots<d_u$, set $\gamma\preceq\eta$ when $t\ge u$ and $a_i\le c_i$ and $b_i\le d_i$ for $i=1,\dots,u$; write $\gamma\prec\eta$ when $\gamma\preceq\eta$ and $\gamma\ne\eta$. A product $\Delta=\delta_1\cdots\delta_w$ is a standard bitableau when $\delta_1\preceq\dots\preceq\delta_w$; the empty product is standard. The letter $\Sigma$ denotes standard bitableaux.

(a) The standard bitableaux are a $K$-vector-space [basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) of $K[X]$.

(b) If the product $\gamma\delta$ of two minors is not a standard bitableau, then $\gamma\delta=\sum x_i\epsilon_i\eta_i$ with $x_i\in K$, $x_i\ne0$, where each $\epsilon_i\eta_i$ is a standard bitableau, $\epsilon_i\prec\gamma$ and $\delta\prec\eta_i$, allowing $\eta_i=1$.

(c) The standard representation of an arbitrary bitableau $\Delta$, its expression as a $K$-linear combination of standard bitableaux $\Sigma$, can be found by successive application of the relations in (b).

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the submatrix determinants.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), for the independence part of the basis assertion.
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md), for the spanning part.
- [Minors, shapes and standard bitableaux](standard-bitableaux.md), with trailing empty minors treated as padding.
- [Standard products span the algebra of maximal minors](spanning-by-standard-maximal-products.md)
- [Specializing the extra columns to a reversed identity matrix](specializing-the-extra-columns.md)

## Proof depends on

- The degree-preserving Knuth–Robinson–Schensted bijection: standard bitableaux without empty padding and ordinary monomials have equal counts in each total degree (Bruns and Conca, Definition 4.4, p. 29, and Theorem 4.5 and the following paragraph, p. 30).
- Controlled two-factor straightening before specialization: preservation of two maximal factors and their combined column multiset, with the first output bounded above by the first input (pp. 5–7). Bare spanning does not include these controls.
- Uniqueness of the standard expansion from (a), applied to the swapped inputs and to the reverse column order for the final nonzero terms. Preservation of the combined row and column multisets under specialization is needed to exclude equality for a nonstandard pair (index exchanges on p. 5 and specialization and bounds on pp. 6–7).
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for comparison with ordinary monomials in each degree.

## Expansion

Handle $m>n$ by transposing the matrix, including the induced isomorphism of polynomial rings and preservation of standard products. Transfer maximal-minor straightening by specializing the extra columns. For (a), compare the homogeneous pieces with the counts of monomials of each total degree via the Knuth–Robinson–Schensted correspondence. For (b), distinguish bounds on intermediate products from bounds on the final nonzero coefficients; formalize the reversed column order and the use of uniqueness. Keep two slots, allowing the empty minor after specialization. Verify that equality in either requested bound would force the other factor by multiset cancellation. For (c), track the successive two-factor replacements through specialization.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, pp. 3–4, for the conventions and Theorem 1.1(a)–(c), attributed there to Doubilet, Rota and Stein; proof, pp. 4–7, and Remark 1.4, p. 7. For the count by degree see §4, Definition 4.4, p. 29, Theorem 4.5 and the paragraph following it, p. 30.
- Book chapter: [*Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66](https://doi.org/10.1007/978-94-007-1092-4_2) (not read; unverified).
