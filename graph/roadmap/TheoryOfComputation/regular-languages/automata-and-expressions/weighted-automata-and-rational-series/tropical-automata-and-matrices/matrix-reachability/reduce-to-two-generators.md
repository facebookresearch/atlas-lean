# Reachability reduces to two generators

Let $S$ be a semiring with represented elements and oracles for sum, product and equality. For every $r\geq 2$ and $n\geq 1$, each of $\operatorname{SReach}(r,n)$, $\operatorname{VReach}(r,n)$ and $\operatorname{MReach}(r,n)$ reduces to the same reachability problem with two generators of size $rn$. The reductions take polynomial time with the stated oracles. The scalar reduction leaves the target scalar unchanged; the vector and matrix reductions preserve whether their target is zero.

## Depends on

- [Matrix, vector and scalar reachability](reachability-problems.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Block matrix multiplication, the two matrix embeddings of §3, and the empty-word reductions of §2.2 (Lemma 1) of the source.

## Sources

- S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*, International Journal of Algebra and Computation 16(3), 603–627 (2006), [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows [arXiv:math/0310028v1](https://arxiv.org/abs/math/0310028v1); Theorem 1(1)–(3) and §§3 and 4.1–4.3.
