# Kronecker product acting on a vectorized matrix

Let $R$ be a commutative semiring, not necessarily with a multiplicative identity, let $m$ and $n$ be finite index sets
and $l$ and $p$ arbitrary ones, and let $A$ be an $l \times m$ matrix, $X$ an $m \times n$ matrix and $B$ a $p \times n$
matrix over $R$. Then

$$(B \otimes A)\operatorname{vec} X = \operatorname{vec}(A X B^{\mathsf T}),$$

where $B \otimes A$ is the [Kronecker product](kronecker.md), with rows indexed by $p \times l$ and columns by
$n \times m$, and $\operatorname{vec}$ is the [vectorization](vec.md): for every $k \in p$ and $i \in l$,
$\sum_{j \in n} \sum_{i' \in m} B_{kj} A_{ii'} X_{i'j} = (A X B^{\mathsf T})_{ik}$.
