# Scalar reachability reduces to vector reachability

Let $S$ be a semiring with represented elements and oracles for sum, product and equality. Scalar reachability for $r$ generators of size $n$ over $S$ reduces in polynomial time with these oracles to vector reachability for $r+1$ generators of size $n+1$ if the target scalar is nonzero, or $n+3$ if it is zero. Here $r,n\geq 1$ and both problems require a nonempty product.

## Depends on

- [Matrix, vector and scalar reachability](reachability-problems.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Block matrix multiplication and the dual coding of §4.4; for a zero target, the trim unambiguous automaton of §2.4 (Lemma 2) of the source.

## Sources

- S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*, International Journal of Algebra and Computation 16(3), 603–627 (2006), [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows [arXiv:math/0310028v1](https://arxiv.org/abs/math/0310028v1); Theorem 1(5) and §4.5.
