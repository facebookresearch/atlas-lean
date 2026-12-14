# The Monge point belongs to every Monge plane

Let $p_0,\ldots,p_n$ be affinely independent in a real inner product affine space with its norm distance, with $n\ge2$. Write $O$ for the circumcentre in the span of the vertices, $G$ for their centroid and $M=O+\tfrac{n+1}{n-1}(G-O)$. For any two vertex indices $i,j$, let $C_{ij}$ be the centroid of the vertices left after omitting those indices. Then $M$ belongs to the Monge plane for $i,j$: the set of points $x$ in the affine span of all the vertices such that $x-C_{ij}$ is perpendicular to $p_i-p_j$. The indices may coincide; then only one vertex is omitted and the perpendicularity condition is automatic.

Source: Mathlib, [Affine.Simplex.mongePoint_mem_mongePlane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L304 "Affine.Simplex.mongePoint_mem_mongePlane").
