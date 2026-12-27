# Hurewicz map h: π_n(X, x_0) → H_n(X), sending the class of f: S^n → X to f_*(α) for a fixed generator α of H_n(S^n)

Let $n \ge 1$ and let $(X, x_0)$ be a pointed space. Give $S^n$ a basepoint $s_0$, and fix a generator $\alpha$ of the infinite cyclic group $H_n(S^n)$ (singular homology with integer coefficients). The *Hurewicz map* $h\colon \pi_n(X, x_0) \to H_n(X)$ sends the homotopy class $[f]$ of a based map $f\colon (S^n, s_0) \to (X, x_0)$ to $f_*(\alpha) \in H_n(X)$. Here $f_*\colon H_n(S^n) \to H_n(X)$ is the homomorphism that $f$ induces on singular homology.

## Depends on

- [The homotopy group $\pi_n(X,x_0)$](../../homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [The unit sphere in $\mathbb{R}^{n+1}$](../../../manifolds-geometric-topology/annulus-theorem/sph.md)
- [The bijection with based homotopy classes of sphere maps](../../homotopy-theory/higher-homotopy-groups/homotopy-group-based-sphere-maps.md), using a fixed identification $I^n/\partial I^n\cong S^n$ taking the collapsed boundary to $s_0$, where $I=[0,1]$.
- [Integral singular homology](integral-homology.md)
- [The singular homology functor](../singular-homology-functor.md), which gives the induced homomorphism $f_*$.
- [Homology of spheres](../singular-homology/homology-of-spheres.md), for $H_n(S^n)\cong\mathbb{Z}$ when $n\ge 1$.
- [Generators of cyclic groups](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Homotopy invariance of singular homology](../singular-homology/homology-homotopy-invariance.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
- Haynes Miller, [MIT 18.905 and 18.906 lecture notes](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=172), 27 August 2021, Lecture 46, p. 147, and Lecture 51, p. 166, before Lemma 51.1. Miller uses compactly generated spaces (Lecture 41, p. 131) and fixes the generator by orienting the sphere.
- ATLAS, [the cube quotient with prescribed basepoint](https://github.com/facebookresearch/atlas-lean/blob/6e2a643acff296bdc7c3a3de5419127cd4b90e53/library/MathlibExt/Topology/Homotopy/CubeBoundarySphere.lean#L162-L169), [top homology of a positive-dimensional sphere](https://github.com/facebookresearch/atlas-lean/blob/6e2a643acff296bdc7c3a3de5419127cd4b90e53/library/MathlibExt/AlgebraicTopology/SingularHomology/Sphere/Homology.lean#L208-L213) with coefficients $\mathbb{Z}$, and [homotopy invariance of integral homology](https://github.com/facebookresearch/atlas-lean/blob/6e2a643acff296bdc7c3a3de5419127cd4b90e53/library/MathlibExt/AlgebraicTopology/SingularHomology/Reduced.lean#L674-L678) for arbitrary spaces.
