# Dot product of vectorized matrices

Let $R$ be a commutative additive monoid with a multiplication, with no law relating the two, let $m$ and $n$ be finite
index sets, and let $A$ and $B$ be $m \times n$ matrices over $R$. Then the dot product of their
[vectorizations](vec.md) is the trace of $A^{\mathsf T} B$:

$$\operatorname{vec} A \cdot \operatorname{vec} B = \sum_{(j, i) \in n \times m} A_{ij} B_{ij} = \operatorname{tr}(A^{\mathsf T} B).$$
