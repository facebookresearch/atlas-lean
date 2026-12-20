# Row-wise tensor product of matrices

Let $n,q,a_1,\ldots,a_q$ be positive integers. For each positive integer $m$, write $[m]=\{1,\ldots,m\}$. For $j\in[q]$, let $A_j$ be a real matrix with rows indexed by $[n]$ and columns indexed by $[a_j]$. Their **row-wise tensor product** is the matrix $A=\bigotimes_{j=1}^q{}^{\mathrm{row}} A_j$ with row set $[n]$ and column set $\prod_{j=1}^q[a_j]$ defined by

$$
A\bigl(i,(u_1,\ldots,u_q)\bigr)=\prod_{j=1}^q A_j(i,u_j),\qquad i\in[n],\quad (u_1,\ldots,u_q)\in\prod_{j=1}^q[a_j].
$$

In particular, $q=1$ gives the original matrix. For $q=2$, numbering columns in lexicographic order gives column number $a_2(u_1-1)+u_2$ for the tuple $(u_1,u_2)$.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §8, definition before Lemma 12 and the iterated product in Lemma 13 (arXiv pp. 22–23). <https://arxiv.org/pdf/0809.5032>
