# Scherk’s square patch is an embedded minimal graph

Put $Q=(-\pi/2,\pi/2)^2$. The locus $e^z\cos x=\cos y$ in $Q\times\mathbb R$ is the graph of the smooth height $h(x,y)=\log(\cos y/\cos x)$, with $\log$ the natural logarithm. The parametrization $X(x,y)=(x,y,h(x,y))$ is a smooth embedding whose inverse on the image is horizontal projection. Write $h_x$ and $h_y$ for the coordinate derivatives, set $W=\sqrt{1+h_x^2+h_y^2}$, and use the upward unit normal $N=(-h_x,-h_y,1)/W$. With $x_1=x$, $x_2=y$, and $\partial_i=\partial/\partial x_i$, let $g$ and $b$ be the matrices with entries $g_{ij}=\langle\partial_iX,\partial_jX\rangle$ and $b_{ij}=\langle\partial_i\partial_jX,N\rangle$ for $i,j\in\{1,2\}$, using the Euclidean inner product. The graph is minimal: its signed mean curvature $H=\tfrac12\operatorname{tr}(g^{-1}b)$ vanishes everywhere on $Q$.

## Depends on

None.

## Proof depends on

- [The graph flux divergence equals twice the upward mean curvature](graph-mean-curvature-flux.md)

## Sources

- Frédéric Paulin, *Introduction topologique à la géométrie*, Université Paris-Saclay M1 course notes, 2025–26 edition, §8.5, p. 340, example (4), using equation (62) on p. 337. https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf
