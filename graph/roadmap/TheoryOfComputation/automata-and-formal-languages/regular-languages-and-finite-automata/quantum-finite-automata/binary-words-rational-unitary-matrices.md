# Binary words embed into rational unitary matrices of size four

Let $\Delta$ be a two-letter alphabet. There is an injective map $M : \Delta^* \to \mathbb{Q}^{4 \times 4}$
that sends the empty word $\varepsilon$ to the identity matrix $I_4$ and satisfies

$$
M(uv) = M(u) M(v), \qquad M(u)^{\mathsf T} M(u) = M(u) M(u)^{\mathsf T} = I_4
$$

for all words $u,v \in \Delta^*$. Thus the matrices are unitary, and distinct words, including the empty word,
have distinct matrices.

## Depends on

- [Unitary matrices](../../../../LinearAlgebra/matrix-algebra/unitary-between/is-unitary-between.md)

## Proof depends on

None.

## Expansion

A good expansion gives a pair of rational quaternions that freely generate a semigroup under multiplication
and a faithful representation of that semigroup by rational unitary $4 \times 4$ matrices.

## Sources

- P. C. Bell and M. Hirvensalo, "On injectivity of quantum finite automata", *Journal of Computer and System Sciences* 122:19–33, 2021, doi:10.1016/j.jcss.2021.05.002; numbering of the version arXiv:1907.01471v2: Theorem 4 with its proof.
