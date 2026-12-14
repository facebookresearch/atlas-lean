# Partial trace of vectorized operators

Let $X=\mathbb{C}^{\Sigma}$ and $Y=\mathbb{C}^{\Gamma}$ be complex Euclidean spaces with standard bases indexed by $\Sigma$ and $\Gamma$, and let $A,B\in\mathrm{L}(Y,X)$ be linear operators from $Y$ to $X$. Let $\operatorname{vec}:\mathrm{L}(Y,X)\to X\otimes Y$ be the operator-vector correspondence in the standard bases, let $*$ denote the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md), and let $\operatorname{Tr}_Y$ denote the partial trace over the second tensor factor. Then

$$
\operatorname{Tr}_Y\bigl(\operatorname{vec}(A)\operatorname{vec}(B)^*\bigr)=AB^*.
$$

## Expansion

The proof uses the rank-one case of the operator-vector correspondence (Watrous, equation (1.129)), which needs its own page; with it, the identity follows by linearity in $A$ and $B$ from the [right partial trace of a rank-one matrix](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right-vec-mul-vec-star.md).

## Depends on

- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Partial trace over the second factor](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Operator-vector basis correspondence](operator-vector-basis-correspondence.md)
- [Partial trace over the second factor](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Right partial trace of a rank-one matrix](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right-vec-mul-vec-star.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equation (1.133), p. 24. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
