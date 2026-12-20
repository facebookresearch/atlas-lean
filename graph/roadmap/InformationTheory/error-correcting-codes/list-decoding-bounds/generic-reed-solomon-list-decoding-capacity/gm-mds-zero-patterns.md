# Zero patterns and the GM-MDS condition

A *zero pattern* for a $k \times n$ matrix is a tuple $(Z_1, \dots, Z_k)$ of subsets of $[n]$; a matrix $M$ *attains* it if $M_{i,j} = 0$ for every $j \in Z_i$, additional zeros being permitted. Let $1 \le k \le n$. Any matrix over a field $F$ that attains the pattern and generates an MDS code of dimension exactly $k$ satisfies the *GM-MDS condition*

$$
\Big|\bigcap_{i \in I} Z_i\Big| + |I| \le k \qquad \text{for every nonempty } I \subseteq [k].
$$

Conversely, under this condition the generic matrix attaining the pattern, whose unprescribed entries are independent indeterminates over $F$ in their rational function field, generates an MDS code of dimension $k$ and minimum distance $n - k + 1$.

## Expansion

Statement prerequisites:

- [Linear code](../../linear-codes/linear-code.md)

## Sources

- Son Hoang Dau, Wentu Song, Zheng Dong, Chau Yuen, "Balanced sparsest generator matrices for MDS codes", ISIT (2013).
- Shachar Lovett, "MDS matrices over small fields: a proof of the GM-MDS conjecture", FOCS (2018); arXiv:1803.02523.
