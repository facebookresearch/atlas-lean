# Two transition matrices for a pair of binary words

Let $\mathbb K=(K,+,\cdot,0,1)$ be a semiring and identify the semigroup of binary words with its image under an [embedding into the multiplication of $K$](binary-word-semigroup-embedding.md). For nonempty words $u,v\in\{a,b\}^+$ define two $2\times 2$ matrices over $\mathbb K$:

$$
A(u,v)=\begin{pmatrix}u&0\\0&v\end{pmatrix},
\qquad
B(u,v)=\begin{pmatrix}u&0\\v&0\end{pmatrix}.
$$

## Depends on

- [Embedding binary words in the multiplication of a semiring](binary-word-semigroup-embedding.md)
- [Semirings and formal power series on a free monoid](../semirings-and-formal-power-series.md)

## Proof depends on

None.

## Sources

- S. Iván, [“Synchronizing weighted automata”](https://doi.org/10.4204/EPTCS.151.21), AFL 2014, *EPTCS* 151, pp. 301–313, §4.2, proof of Proposition 5, p. 306: definitions of $A(u,v)$ and $B(u,v)$.
