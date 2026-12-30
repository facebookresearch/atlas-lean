# Planar halving-pair count

Let $n\in\mathbb N$, let $I_n=\{i\in\mathbb N:i<n\}$, and let $P:I_n\to\mathbb R^2$ be a labelled configuration. For points $p=(p_x,p_y)$, $q=(q_x,q_y)$, and $r=(r_x,r_y)$, define their orientation determinant by

$$
\operatorname{orient}(p,q,r)=(q_x-p_x)(r_y-p_y)-(q_y-p_y)(r_x-p_x).
$$

For labels $i,j,\ell\in I_n$, write $D_P(i,j,\ell)=\operatorname{orient}(P(i),P(j),P(\ell))$. The configuration is in general position if $P$ is injective and $D_P(i,j,\ell)\ne 0$ for every three pairwise distinct labels.

Put $t_n=\lfloor\max\{n-2,0\}/2\rfloor$, where subtraction inside the maximum is ordinary integer subtraction. The halving-pair count $H(P)$ is the number of pairs $(i,j)\in I_n^2$ with $i<j$ for which exactly $t_n$ labels $\ell\in I_n$ satisfy $D_P(i,j,\ell)>0$ and exactly $t_n$ satisfy $D_P(i,j,\ell)<0$. The endpoint labels never contribute to either side count. If $n<2$, there is no pair and $H(P)=0$. For even $n\ge 2$ in general position, the tests say that the line through the pair leaves exactly $(n-2)/2$ points on each open side. The order $i<j$ counts each unordered pair only once.

## Sources

- Standard discrete-geometry definition stated here; see also OpenAI, *Power savings for planar halving lines and k-sets* (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material (OpenAI, *Power savings for planar halving lines and k-sets*), which we have not read; we have not checked the statement against a source.
