# Constructing the matrices for a Diophantine cut-point

The proof obligation is to construct the letter matrices for a homogeneous integer polynomial, first as weights and then as probabilities. Bell’s construction in §3.1 has three steps to account for:

- Represent the powers of the variables in one monomial by entries in a Kronecker product. Track which row and column give the monomial and the common row sum of its letter matrices.
- Combine the monomials by direct sum. Preserve upper triangularity and the pairwise commutation of the letter matrices in a common state order.
- Normalize the row sums and initial weights. Account for the negative coefficients by exchanging final and nonfinal states in their summands, so that the cut-point has the offset in equation (12).

## Depends on

- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)

## Proof depends on

- [Kronecker product over a finite set of indices](../../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/finset-kron.md)
- [Mixed-product rule for Kronecker products over a finite set](../../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/finset-kron-mul-finset-kron.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, Lemmas 4 and 7 and §3.1, equations (1)–(12), in the [author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
