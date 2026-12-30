# Correspondence with a prescribed first pair as mortality of 3 × 3 matrices

Let $b\ge1$ and $k\ge1$ be integers and let $(u_1,v_1),\dots,(u_k,v_k)$ be pairs of words over $\{1,\dots,b\}$; empty words and repeated pairs are allowed. For a finite sequence $w=i_1\cdots i_t$ of indices put $u_w=u_{i_1}\cdots u_{i_t}$ and $v_w=v_{i_1}\cdots v_{i_t}$, both empty if $t=0$.

Put $p=b+1$, and for a word $x=a_1\cdots a_m$ let $\sigma(x)=\sum_{l=1}^ma_l\,p^{m-l}$, with $\sigma(\varepsilon)=0$ for the empty word $\varepsilon$. Define the $3\times3$ integer matrices

$$
W_i=\begin{pmatrix}p^{|u_i|}&0&0\\0&p^{|v_i|}&0\\ \sigma(u_i)&\sigma(v_i)&1\end{pmatrix},\qquad
B_j=\begin{pmatrix}\sigma(u_j)&\sigma(v_j)&1\\-\sigma(u_j)&-\sigma(v_j)&-1\\0&0&0\end{pmatrix}\qquad(1\le i,j\le k).
$$

For every $j$, some nonempty product of matrices from $\{W_1,\dots,W_k,B_j\}$, with repetitions allowed, is the zero matrix if and only if there is a sequence $w$ of indices, possibly empty, with $u_ju_w=v_jv_w$.

Consequently the pairs $(u_1,v_1),\dots,(u_k,v_k)$ form a solvable instance of the [Post correspondence problem](../../post-correspondence-problem/pcp.md) if and only if at least one of the $k$ sets $\{W_1,\dots,W_k,B_j\}$, $1\le j\le k$, is [mortal](the-matrix-mortality-problem.md).

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [The matrix mortality problem](the-matrix-mortality-problem.md)

## Expansion

A good expansion proves that $(x,y)\mapsto$ the matrix with diagonal $p^{|x|},p^{|y|},1$ and last row $(\sigma(x),\sigma(y),1)$ is multiplicative, that $\sigma$ is injective, and that every matrix $B_jW_{i_1}\cdots W_{i_t}B_j$ is an integer multiple of $B_j$.

## Related results

- [Zero products encode correspondence with prescribed ends](correspondence-zero-factors.md), which uses one matrix fewer for instances in which both the first and the last pair are prescribed.

## Sources

- ATLAS, [The Post correspondence problem](../../post-correspondence-problem/pcp.md) and [The matrix mortality problem](the-matrix-mortality-problem.md), for the definitions only. The two equivalences are derived here.
