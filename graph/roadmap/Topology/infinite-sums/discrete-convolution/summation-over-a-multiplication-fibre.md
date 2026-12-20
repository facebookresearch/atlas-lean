# Summation over a multiplication fibre

Let $M$ be a monoid, $S$ a commutative semiring, and $E,E',F$ modules over $S$, with a topology on $F$. Given a bilinear map $B:E\times E'\to F$ and functions $f:M\to E$, $g:M\to E'$, their convolution at $x\in M$ is the unconditional sum of $B(f(a),g(b))$ over all ordered pairs $(a,b)$ with $ab=x$. The sum uses the total infinite-sum operation, which gives zero when the family is not summable.

## Sources

Source: Mathlib, [`DiscreteConvolution.convolution`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/DiscreteConvolution.lean#L110 "DiscreteConvolution.convolution").
