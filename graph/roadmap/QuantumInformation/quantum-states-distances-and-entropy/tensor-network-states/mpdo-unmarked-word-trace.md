# Trace of an encoded word without marker letters

Let $Y_1,\ldots,Y_5$ be $3\times3$ integer matrices and let $A_1,\ldots,A_7$ be their symmetric-square encoding. For an integer $L\ge1$ and any sequence $i_1,\ldots,i_L\in\{1,\ldots,5\}$, set $G=Y_{i_1}\cdots Y_{i_L}$. Then

$$
\operatorname{tr}(A_{i_1}\cdots A_{i_L})=\frac{(\operatorname{tr}G)^2+\operatorname{tr}(G^2)}{2}+1.
$$

This value is strictly positive if one invertible real $3\times3$ matrix $Q$ makes every $QY_iQ^{-1}$ upper triangular, meaning that its entries below the diagonal vanish.

## Depends on

- [Symmetric-square encoding for the MPDO reduction](mpdo-symmetric-square-encoding.md)

## Proof depends on

None.

## Sources

- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", Journal of Mathematical Physics 57(7), 071902 (2016), doi:10.1063/1.4954983; arXiv:1512.05709v2, Section II, proof of Lemma 3, Equation (11) and the following paragraph, p. 3.
