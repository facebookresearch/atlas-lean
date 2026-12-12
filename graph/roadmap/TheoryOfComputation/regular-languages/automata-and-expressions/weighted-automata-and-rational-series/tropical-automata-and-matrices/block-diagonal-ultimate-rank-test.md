# A block-diagonal test for negative tropical spectral radius

For a $d\times d$ matrix $M$ over $\mathbb Z_{\max}$, with $d\ge1$, form the $(2d+1)\times(2d+1)$ matrix $\widehat M$ with diagonal blocks $M,M,(0)$ and every off-block entry equal to $-\infty$. Its ultimate rank satisfies

$$
\begin{cases}
\operatorname{urk}(\widehat M)=1 & \text{if }\rho(M)<0,\\
\operatorname{urk}(\widehat M)\ge 2 & \text{if }\rho(M)\ge 0.
\end{cases}
$$

For any finite family $\Gamma$ of these $d\times d$ matrices, let $\widehat\Gamma=\{\widehat M:M\in\Gamma\}$. Then

$$
\langle\widehat\Gamma\rangle=\{\widehat M:M\in\langle\Gamma\rangle\},
$$

where the brackets denote the generated matrix submonoids.

## Depends on

- [Products of matrices over the integer max-plus semiring](max-plus-matrix-products.md)
- [Spectral radius of a tropical matrix](tropical-matrix-spectral-radius.md)
- [Ultimate rank of a tropical matrix](ultimate-rank-of-a-tropical-matrix.md)

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §4.3, proof of Theorem 9, p. 19:9 (block construction and the two cases for its critical graph).
