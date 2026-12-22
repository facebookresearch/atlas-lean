# The binomial coefficient operation on a binomial structure

Suppose $M$ is an abelian group with a distinguished element $1$, natural-number powers, and a binomial structure with rising operation $B$. For $x\in M$ and $n\in\mathbb N$ the binomial coefficient operation is defined by

$$
\binom{x}{n}=B(x-n\cdot1+1,n).
$$

The multiple $n\cdot1$ is formed in the additive group. The definition does not require multiplication on $M$.

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, §1, Notation 1.2, p. 3, for the classical falling-factorial quotient in a commutative binomial ring. The declaration defines the operation by shifting the rising operation and assumes only an additive commutative group with one, natural powers and a binomial structure.
- Mathlib: [Ring.choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L385 "Ring.choose").
