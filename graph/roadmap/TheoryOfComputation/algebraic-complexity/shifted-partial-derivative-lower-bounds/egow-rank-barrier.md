# Efremenko–Garg–Oliveira–Wigderson: barriers for rank methods

Let $\mathbb F$ be an infinite field, let $d, n$ be natural numbers, and let $L$ be a linear map from the tensors of order $d$ and side $n$, written as coefficient arrays $(\mathrm{Fin}\,n)^d \to \mathbb F$, to the $I \times J$ matrices over $\mathbb F$ for finite index sets $I, J$. If $L$ sends every pure tensor, a product $a_1 \otimes \cdots \otimes a_d$ of one vector from each block (a tensor of [tensor rank](../matrix-multiplication-exponent/tensor-rank.md) at most one), to a matrix of rank at most $r$, then

$$
\operatorname{rank} L(T) \le r \cdot 2^d \cdot n^{\lfloor d/2 \rfloor}
$$

for every tensor $T$ of order $d$ and side $n$.

## Sources

- K. Efremenko, A. Garg, R. Oliveira, A. Wigderson, "Barriers for rank methods in arithmetic complexity", ITCS (2018), arXiv:1710.09502, Lemmas 3.2 and 3.5 and Theorem 4.4. The source states the barrier over fields of size polynomial in $n$ and $d$; the bound above is stated over infinite fields.
