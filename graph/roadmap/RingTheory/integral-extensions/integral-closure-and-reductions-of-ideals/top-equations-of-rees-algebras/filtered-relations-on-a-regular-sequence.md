# Relations on a regular sequence with coefficients in an ideal power

Let $R$ be a commutative ring with identity, $I$ a proper ideal and $x_1,\ldots,x_s\in I$ a regular sequence on $R$, with $s\ge1$. In $G=\bigoplus_{j\ge0} I^j/I^{j+1}$ suppose the degree-one classes $x_1^*,\ldots,x_{s-1}^*$ form a regular sequence. For $s=1$ the latter list is empty.

Let $m\ge1$ and $a_i\in I^m$ satisfy $\sum_{i=1}^s x_i a_i=0$. Then there exist $b_{ij}\in I^{m-1}$, with $b_{ii}=0$ and $b_{ij}=-b_{ji}$, such that

$$
a_i=\sum_{j=1}^s x_j b_{ij}\qquad(1\le i\le s).
$$

Here $I^0=R$. No condition on the last initial form $x_s^*$ is needed.

## Depends on

- [Regular sequence on a module](../../../local-rings/regular-sequence.md)
- [Adic associated graded ring](../../../local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-associated-graded.md)
- [Adic symbol](../../../local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-symbol.md)

## Proof depends on

- For each prefix $J_h=(x_1,\ldots,x_h)$ with $0\le h<s$, the intersection identity $J_h\cap I^m=J_h I^{m-1}$ for $m\ge1$.

## Expansion

Check the source for the graded regularity range. Prove the intersection identity by passing to the associated graded ring modulo each preceding prefix, then eliminate the last coefficient of the relation.

## Sources

- Ferran Muiños and Francesc Planas-Vilanova, *The equations of Rees algebras of equimultiple ideals of deviation one*, DOI 10.1090/S0002-9939-2012-11398-X.
