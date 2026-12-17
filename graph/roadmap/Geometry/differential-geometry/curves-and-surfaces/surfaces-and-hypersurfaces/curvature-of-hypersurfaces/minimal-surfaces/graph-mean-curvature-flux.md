# The graph flux divergence equals twice the upward mean curvature

Let $D\subset\mathbb R^2$ be open, let $h:D\to\mathbb R$ be smooth, and put $X(x,y)=(x,y,h(x,y))$ and $W=\sqrt{1+|\nabla h|^2}$. Use the upward unit normal $N=(-h_x,-h_y,1)/W$. With $x_1=x$ and $x_2=y$, set $g_{ij}=\langle\partial_iX,\partial_jX\rangle$ and $b_{ij}=\langle\partial_i\partial_j X,N\rangle$ for $i,j\in\{1,2\}$, and take the signed mean curvature to be $H=\tfrac12\operatorname{tr}(g^{-1}b)$. Subscripts on $h$ denote coordinate derivatives. Pointwise on $D$,

$$
2H=\operatorname{div}\!\left(\frac{\nabla h}{W}\right)=\frac{(1+h_y^2)h_{xx}-2h_xh_yh_{xy}+(1+h_x^2)h_{yy}}{W^3},
$$

where $\operatorname{div}(F_1,F_2)=\partial_xF_1+\partial_yF_2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Frédéric Paulin, *Introduction topologique à la géométrie*, Université Paris-Saclay M1 course notes, 2025–26 edition, §8.5, p. 337, equation (62) and the comparison with the preceding divergence formula. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf
