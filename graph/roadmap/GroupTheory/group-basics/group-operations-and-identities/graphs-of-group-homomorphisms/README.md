# Graphs of group homomorphisms

For groups $G,H$ and a homomorphism $f:G\to H$, its graph is the subgroup of $G\times H$ with underlying set $\{(g,f(g)):g\in G\}$. Its identity is $(1_G,1_H)$. Multiplication and inversion are coordinatewise, as in $G\times H$: for $x,y\in G$,

$$
\begin{aligned}
(x,f(x))(y,f(y))&=(xy,f(x)f(y)),\\
(x,f(x))^{-1}&=(x^{-1},f(x)^{-1}).
\end{aligned}
$$

## Idea

Picture inputs as columns and outputs as rows. Each column has one mark, even when several columns share the same row. Keeping the column as well as the row distinguishes the graph from the image of the map.

## Statements

- [The graph subgroup of a homomorphism](the-graph-subgroup-of-a-homomorphism.md) — `MonoidHom.graph`.
- [A graph as the image of a product homomorphism](a-graph-as-the-image-of-a-product-homomorphism.md) — realises the graph subgroup as an image, giving a second description of the same construction.
