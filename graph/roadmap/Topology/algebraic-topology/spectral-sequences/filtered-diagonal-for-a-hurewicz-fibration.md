# A filtered diagonal for a Hurewicz fibration

Let $p\colon X\to B$ be a Hurewicz fibration over a CW complex with chosen vertex $b$ and fibre $F=p^{-1}(b)$. Put $X_i=p^{-1}(B^{(i)})$. There is a homotopy $h$ from the diagonal of $B$ to a cellular map $D_B\colon B\to B\times B$ for the product CW structure, stationary at $b$. It lifts to a homotopy $H$ from the diagonal of $X$ to a map $D\colon X\to X\times X$ with

$$
(p\times p)H(t,x)=h(t,p(x)),\qquad D(X_k)\subseteq\bigcup_{i+j=k} X_i\times X_j
$$

for $t\in[0,1]$, $x\in X$ and $k\ge0$. The homotopy on $F$ takes values in $F\times F$.

## Depends on

- [Hurewicz fibration](hurewicz-fibration.md)
- [CW complexes](../homotopy-theory/cw-complex.md)

## Proof depends on

- [Cellular approximation theorem](../homotopy-theory/cellular-approximation-theorem.md)

## Sources

- John Rognes, [*Spectral Sequences*](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9580v21/spseq.pdf), MAT9580, University of Oslo, Spring 2021, Proposition 6.4.7, p. 135.
