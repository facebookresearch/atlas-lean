# The lines contained in a regulus

Give a point $(x,y,z)$ of $\mathbb R^3$ the homogeneous coordinates $(x,y,z,1)$, with indices $x,y,z,h$. The **Plücker coordinates** of a [line](is-line.md) through two different points with the homogeneous coordinates $A$ and $B$ are the six numbers $\pi_{ij}=A_iB_j-A_jB_i$, $i<j$ in this order of the indices. They are not all $0$. Another basis of the plane in $\mathbb R^4$ spanned by $A$ and $B$ multiplies all six numbers by the determinant of the change of basis, so they represent one point of the projective space of $\mathbb R^6$, the image of this plane under the [Plücker map](../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/injectivity-of-the-plucker-map/plucker-map.md); below, equality of Plücker coordinates means equality up to a common factor other than $0$.

Let $\mathcal R$ be a [regulus](regulus.md). There are two families $\pi^{(1)},\pi^{(2)}$, each of six real quadratic forms $\pi^{(\nu)}_{ij}(s,t)$ in two variables, such that

1. for each $\nu\in\{1,2\}$ the six forms of the family have no common real zero other than $(0,0)$;
2. every line contained in $\mathcal R$ has the Plücker coordinates $\pi^{(\nu)}_{ij}(s,t)$ for some $\nu\in\{1,2\}$ and some $(s,t)\in\mathbb R^2\setminus\{(0,0)\}$.

So the lines contained in $\mathcal R$ belong to two families, the rulings of a quadric that contains $\mathcal R$.

## Depends on

- [Lines in $\mathbb R^3$](is-line.md)
- [Reguli in three-dimensional incidence geometry](regulus.md)
- [Plücker map](../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/injectivity-of-the-plucker-map/plucker-map.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
