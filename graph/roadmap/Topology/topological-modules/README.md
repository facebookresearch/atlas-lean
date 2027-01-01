# Topological modules and vector spaces

Modules and vector spaces over topological rings with continuous operations: continuous linear, multilinear, alternating and affine maps and equivalences, closed submodules and topological complements, finite-dimensional spaces, module topologies, weak and weak-star topologies, and topologies on spaces of continuous linear maps; normed and Banach spaces are in Analysis.

Topological vector spaces. In a topological module over a topological ring $R$ the additive group is topological and scalar multiplication $R \times M \to M$ is jointly continuous, which asks more than continuity of the action by each fixed scalar. It is a topological vector space when the scalars form a topological field. The topology of a topological vector space need not come from a norm, and completeness is a separate condition.

Neighbourhoods of zero and quotients. Translation carries the neighbourhoods of zero to the neighbourhoods of any other vector, so a linear map between topological modules is continuous as soon as it is continuous at zero. The quotient by a submodule, with the quotient topology, is again a topological module, since scalar multiplication descends to it ([`Submodule.continuousSMul_quotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Basic.lean#L350 "Submodule.continuousSMul_quotient")), and the quotient by a closed submodule is Hausdorff ([`Submodule.t3_quotient_of_isClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Basic.lean#L356 "Submodule.t3_quotient_of_isClosed")).

Product topology and supremum norm. Give $\mathbb R^{\mathbb N}$ the product topology. The vectors $e_n$ with a single $1$ in coordinate $n$ converge to zero, since each fixed coordinate is eventually zero. These vectors also lie in the space of bounded sequences, but do not converge to zero in its supremum norm, where each of them has norm $1$. Convergence in a product topology gives no uniform control of all coordinates.

- [Continuous perfect pairings](continuous-perfect-pairings/README.md)
- [Finite-dimensional subspaces are complete](complete-of-finite-dimensional.md)
- [Closed submodule of a module equipped with a topology](closed-linear-subspace.md)
- [Weak-star topology on the continuous dual](weak-star-topology.md)
- [Continuous dual of a topological module](dual-space.md)
- [Homology quotients of topological module complexes](homology-quotients-of-topological-module-complex/README.md)
- [Zero objects among topological modules](is-zero-of-subsingleton.md)
- [Continuous linear equivalences](continuous-linear-equivalences/README.md)
- [Continuous linear maps](continuous-linear-maps/README.md)
- [Operator neighbourhoods for uniform convergence on a family](operator-neighbourhoods-for-uniform-convergence/README.md)
- [Balanced sets](balanced-sets/README.md)
- [Local convexity via convex neighbourhoods](local-convexity-via-convex-neighbourhoods/README.md)
- [Absolutely convex sets](absolutely-convex-sets/README.md)
- [Kernels of maps to simple modules are closed or dense](kernels-of-maps-to-simple-modules-are-closed-or/README.md)
- [Continuous affine maps](continuous-affine-maps/README.md)
- [Bundling bilinear maps on finite-dimensional factors as continuous maps](bundling-bilinear-maps-on-finite-dimensional-fac/README.md)
- [Local convexity for uniform convergence of operators](local-convexity-for-uniform-convergence-of-opera/README.md)
- [Continuity of an affine map and its linear part](continuity-of-an-affine-map-and-its-linear-part/README.md)
- [Topological complements and continuous projections](topological-complements-and-continuous-projectio/README.md)
- [Continuous scalar multiplication by nonnegative scalars](continuous-scalar-multiplication-by-nonnegative/README.md)
- [Von Neumann bounded sets](von-neumann-bounded-sets/README.md)
- [Weak topologies from bilinear pairings](weak-topologies-from-bilinear-pairings/README.md)
- [Continuous multilinear maps](continuous-multilinear-maps/README.md)
- [Topologies defined by seminorms](topologies-defined-by-seminorms/README.md)
- [Linear maps on finite-dimensional spaces are continuous](linear-maps-on-finite-dimensional-spaces-are-continuous.md)
