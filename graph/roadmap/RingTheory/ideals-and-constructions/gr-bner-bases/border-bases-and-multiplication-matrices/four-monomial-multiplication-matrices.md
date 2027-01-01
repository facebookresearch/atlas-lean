# Generic multiplication matrices for a four-monomial order ideal

Let $K$ be a field and take the order ideal $O=\{1,x,y,xy\}$ in $K[x,y]$, ordered as written. Index its border in the order $x^2,y^2,x^2y,xy^2$. For $1\leq i,s\leq 4$, let $c_{is}$ be the independent coefficient indeterminate for the $i$-th monomial of $O$ in the relation for the $s$-th border monomial. Then the generic multiplication matrices for $x$ and $y$, respectively, are

$$
A_x=\begin{pmatrix}
0 & c_{11} & 0 & c_{13}\\
1 & c_{21} & 0 & c_{23}\\
0 & c_{31} & 0 & c_{33}\\
0 & c_{41} & 1 & c_{43}
\end{pmatrix},\qquad
A_y=\begin{pmatrix}
0 & 0 & c_{12} & c_{14}\\
0 & 0 & c_{22} & c_{24}\\
1 & 0 & c_{32} & c_{34}\\
0 & 1 & c_{42} & c_{44}
\end{pmatrix}.
$$

## Depends on

- [Columns of the generic multiplication matrices](matrix-columns.md)

## Proof depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)

## Proof

Multiplying the ordered monomials by $x$ gives $x,x^2,xy,x^2y$; multiplying them by $y$ gives $y,xy,y^2,xy^2$. Removing the monomials already in $O$ leaves exactly the four listed border monomials. The column rule gives coordinate columns in positions $1$ and $3$ for $A_x$, and in positions $1$ and $2$ for $A_y$. The remaining columns use coefficient columns $1$ and $3$ for $A_x$, and $2$ and $4$ for $A_y$, in that order.

## Sources

- M. Kreuzer, L. N. Long, and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Definition 3.1(b), p. 6, and Example 3.6, p. 8.
