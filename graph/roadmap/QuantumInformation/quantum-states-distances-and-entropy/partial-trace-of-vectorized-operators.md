# Partial trace of vectorized operators

Let $X=\mathbb{C}^{\Sigma}$ and $Y=\mathbb{C}^{\Gamma}$ be complex Euclidean spaces with standard bases indexed by $\Sigma$ and $\Gamma$, and let $A,B\in\mathrm{L}(Y,X)$ be [linear operators](../../Algebra/modules/linear-map.md) from $Y$ to $X$. Let $\operatorname{vec}:\mathrm{L}(Y,X)\to X\otimes Y$ be the [operator-vector correspondence](operator-vector-correspondence.md) in the standard bases, let $*$ denote the [adjoint](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md), and let $\operatorname{Tr}_Y$ denote the [partial trace](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md) over the second tensor factor. Then

$$
\operatorname{Tr}_Y\bigl(\operatorname{vec}(A)\operatorname{vec}(B)^*\bigr)=AB^*.
$$

## Depends on

- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Partial trace over the second factor](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../Analysis/operator-theory/bounded-operators/hilbert-adjoint-operator.md)
- [Linear map](../../Algebra/modules/linear-map.md)

## Proof depends on

- [Operator-vector basis correspondence](operator-vector-basis-correspondence.md)
- [Partial trace over the second factor](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Right partial trace of a rank-one matrix](../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right-vec-mul-vec-star.md)

## Expansion

- Prove that $\operatorname{vec}(uv^{\mathsf T})=u\otimes v$ for $u\in X$ and $v\in Y$ (Watrous, 2019, Chapter 1, equation (1.129) applied to $\bar v$, p. 23).

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Chapter 1, equation (1.133), p. 24. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- Version read: the author's online copy at the link above (PDF of 21 March 2019), SHA-256 c8f30116586435fc265273b09ca2d63f4912a5d4b8901db1ada84b03373c6325.
