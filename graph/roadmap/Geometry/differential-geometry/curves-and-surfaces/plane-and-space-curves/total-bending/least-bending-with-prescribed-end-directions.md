# Least bending with prescribed end directions

Fix distinct points $p,q\in\mathbb R^3$ and arbitrary unit vectors $u,v\in\mathbb R^3$. Let $w=(q-p)/\|q-p\|$ and $A=\angle(u,w)+\angle(v,w)$, using unsigned angles in $[0,\pi]$. Consider all smooth regular arcs on compact intervals of positive length from $p$ to $q$ whose initial and terminal forward unit tangents are $u$ and $v$.

The infimum of their total curvatures $\Phi=\int\kappa\,ds$, with $s$ arclength and $\kappa$ curvature, is $A$. For every $\varepsilon>0$ such an arc exists with $\Phi<A+\varepsilon$. No attainment is required.

## Depends on

- [Bending along arcs and across joints](joints.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)

## Proof depends on

- [Forward chord bound for space arcs](forward-chord-bound-for-space-arcs.md)

## Expansion

Construct the two short turns between the prescribed directions and the common chord direction. Join them smoothly by a middle arc with arbitrarily small total curvature. Include the cases of parallel and opposite directions, and keep the positions and both endpoint directions exact.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §4B, Lemma 4.2 and Exercise 4.3, p. 42, and the three-arc construction for 4.3, p. 190.
