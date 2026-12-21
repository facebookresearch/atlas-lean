# Tracial von Neumann algebras

Let $H$ be a separable complex [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md), and let $B(H)$ denote its algebra of [bounded linear operators](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md). For a subset $S\subseteq B(H)$, its commutant is

$$
S'=\{y\in B(H):xy=yx\text{ for every }x\in S\}.
$$

Let $M\subseteq B(H)$ be a von Neumann algebra: a $^*$-subalgebra of $B(H)$ with $M=M''$, where $M''=(M')'$. Write $1$ for its identity and $x^*$ for the [adjoint](../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md) of $x\in M$.

A tracial von Neumann algebra is a pair $(M,\tau)$ in which $\tau:M\to\mathbb C$ is a positive linear functional with $\tau(1)=1$ and the following properties:

- Faithfulness: for every $x\in M$, $\tau(x^*x)=0$ if and only if $x=0$.
- Normality: the restriction of $\tau$ to the unit ball of $M$ is continuous in the weak operator topology, the coarsest topology on $B(H)$ in which every map $x\mapsto\langle x\xi,\eta\rangle$ with $\xi,\eta\in H$ is continuous.
- Traciality: $\tau(xy)=\tau(yx)$ for every $x,y\in M$.

The functional $\tau$ is called a trace. The associated trace-norm is

$$
\|x\|_2=\sqrt{\tau(x^*x)}\qquad(x\in M).
$$

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

None.

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Section 2.1 (commutants, tracial von Neumann algebras and the trace-norm).
