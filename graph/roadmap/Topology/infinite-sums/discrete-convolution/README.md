# Discrete convolution

Let $M$ be a monoid, $S$ a commutative semiring, and $E,E',F$ modules over $S$, with a topology on $F$. Given a bilinear map $B:E\times E'\to F$ and functions $f:M\to E$, $g:M\to E'$, their convolution at $x\in M$ is the unconditional sum of $B(f(a),g(b))$ over all ordered pairs $(a,b)$ with $ab=x$. The sum uses the total infinite-sum operation, which gives zero when the family is not summable.

## Idea

Each factorization of the output index contributes once. For an additive index monoid the corresponding fibres are the pairs of indices with prescribed sum.

## Statements

- [Summation over a multiplication fibre (`DiscreteConvolution.convolution`)](summation-over-a-multiplication-fibre.md)
