# The diagonal map preserves neighbors on a checkerboard torus

Fix an integer $\ell\ge 2$ and let $R=\mathbb Z/(2\ell)\mathbb Z$. For $(i,j)\in R^2$ let $F_{i,j}=\{i,i+1\}\times\{j,j+1\}$, with all coordinates computed in $R$. Call $F_{i,j}$ even when $i+j$ is even; this parity is independent of the chosen integer representatives. The map $g:R^2\to\{F_{i,j}:i+j\text{ is even}\}$ given by $g(u,v)=F_{u+v,u-v}$ sends the four points $(u+1,v)$, $(u-1,v)$, $(u,v+1)$, and $(u,v-1)$ bijectively onto the even faces that share exactly one vertex with $g(u,v)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-E, the even-face map in the forward direction of the tiling reduction, p. 11.
