# At most five mutually unbiased bases in dimension six

Let $(B_r)_{r=1}^n$ be a family of orthonormal bases of $\mathbb C^6$, each indexed by six vectors. Assume that for every distinct $r,s$ and every pair of vectors $u\in B_r$, $v\in B_s$, the squared modulus of the Hermitian inner product is $1/6$. Then $n\leq5$. The statement does not exclude four bases and makes no assertion about existence of a five-basis family.

## Depends on
Orthonormal bases in complex Euclidean dimension six and squared, rather than unsquared, unbiasedness between distinct bases.

## Proof depends on

- [Order-six Hadamard Fourier vanishing](../../LinearAlgebra/special-matrices/hadamard-and-complex-hadamard-matrices/order-six-hadamard-fourier-vanishing.md).
- [Completion of d mutually unbiased bases in dimension d](completion-of-d-mutually-unbiased-bases.md), for the completion of six mutually unbiased bases to seven.

The argument also needs a seven-basis obstruction that uses simultaneous transition-matrix vanishing and the mixed Gram certificate.

## Expansion

Normalize one basis and handle the exceptional Tao equivalence before applying Fourier constraints to every required transition matrix. Justify the seven-basis mixed Gram obstruction. The six-to-seven completion, which keeps the original bases, is the case $d=6$ of [the completion theorem](completion-of-d-mutually-unbiased-bases.md). Restrict larger candidate families to six before using nonexistence.

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MUBSix.lean#L56-L61) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/266.md).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
