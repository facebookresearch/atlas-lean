# Trace of an encoded word with marker letters

Let $Y_1,\ldots,Y_5$ be $3\times3$ integer matrices with rows and columns indexed by $0,1,2$, and let $A_1,\ldots,A_7$ be their symmetric-square encoding. Take an integer $L\ge1$ and a word $i_1,\ldots,i_L\in\{1,\ldots,7\}$ containing $k\ge1$ occurrences of $6$ or $7$. Read the word cyclically and cut immediately after every such occurrence. Each of the resulting $k$ pieces consists of a possibly empty block of letters from $\{1,\ldots,5\}$ followed by one letter from $\{6,7\}$. For $1\le\ell\le k$, let $G_\ell$ be the ordered product of the $Y_i$ for the block in piece $\ell$, with the $3\times3$ identity as the empty product. If $r$ is the number of occurrences of $7$, then

$$
\operatorname{tr}(A_{i_1}\cdots A_{i_L})=\prod_{\ell=1}^{k}\bigl((G_\ell)_{00}\bigr)^2+(-1)^r.
$$

## Depends on

- [Symmetric-square encoding for the MPDO reduction](mpdo-symmetric-square-encoding.md)

## Proof depends on

None.

## Sources

- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", Journal of Mathematical Physics 57(7), 071902 (2016), doi:10.1063/1.4954983; arXiv:1512.05709v2, Section II, proof of Lemma 3, Equations (10), (12), and (13) and the arguments for repeated markers, p. 3.
