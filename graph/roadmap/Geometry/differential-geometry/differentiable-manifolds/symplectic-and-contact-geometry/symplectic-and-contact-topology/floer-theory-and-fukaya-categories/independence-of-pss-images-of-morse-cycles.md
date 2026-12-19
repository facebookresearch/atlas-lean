# Independence of PSS images of Morse cycles

Let $(M,\omega)$ be a closed symplectic manifold. Take $S^1=\mathbb R/(2\pi\mathbb Z)$ and a smooth Hamiltonian $H:S^1\times M\to\mathbb R$. Write $\phi_H^t$ for the flow from time zero of $X_{H_t}$, with $\omega(X_{H_t},\cdot)=dH_t$. Suppose every fixed point $p$ of $\phi_H^{2\pi}$ has $I-d(\phi_H^{2\pi})_p$ invertible. Let $\mathcal P(H)$ be the set of contractible parametrized periodic orbits, without cappings.

Use the Novikov field $\Lambda$ of series $\sum_{r\in\Gamma} a_r T^r$ with $a_r\in\mathbb Q$, $\Gamma=\omega(H_2(M;\mathbb Z))\subset\mathbb R$ the group of symplectic periods, and only finitely many nonzero terms with $r\le L$ for each $L\in\mathbb R$. Let $F$ be the free $\Lambda$-vector space with basis $\mathcal P(H)$.

Take a Euclidean Morse–Smale pair $(f,g)$ on $M$: $f$ is a Morse function, $g$ is a Riemannian metric, and the unstable and stable manifolds of any two critical points for the negative gradient flow intersect transversely. Near each critical point $p$, use coordinates centered at $p$ in which $g$ is Euclidean and $f$ is $f(p)$ plus a sum of signed half-squares. Choose orientations of the unstable manifolds. Let $(C_{\mathbb Q},d_{\mathbb Q})$ be its rational Morse complex and $(C,d)$ its extension to $\Lambda$, with $C=C_{\mathbb Q}\otimes_{\mathbb Q}\Lambda$ and $d=d_{\mathbb Q}\otimes \operatorname{id}_{\Lambda}$, using the total chain spaces.

Assume there are $\Lambda$-linear maps $P:C\to F$ (PSS), $S:F\to C$ (SSP) and $\iota,h:C\to C$ with

$$
\iota d=d\iota,\qquad \iota\text{ invertible},\qquad \iota-SP=dh+hd.
$$

Set $k=\sum_{j=0}^{\dim M}\dim_{\mathbb Q}H_j(M;\mathbb Q)$. If $c_1,\ldots,c_k$ are rational Morse cycles representing a basis of Morse homology, then

$$
P(c_1\otimes 1),\ldots,P(c_k\otimes 1)
$$

are linearly independent over $\Lambda$ in $F$. No differential on $F$ is assumed.

## Depends on

- [Periodic Hamiltonian orbits and fixed points of the return map](periodic-orbits-and-fixed-points-of-the-return-map.md)
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)
- [Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries](../../../../../../CategoryTheory/homological-algebra/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Singular homology functor](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Free module](../../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Linearly independent family](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [The universal property of the tensor product of modules](../../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Tensor Bifunctor At flip obj preserves Homology](../../../../../../Algebra/categories-of-algebraic-structures/modules/tensor-products-of-modules-in-independent-univer/homology-preservation-by-flat-factors-in-indepen/tensor-bifunctor-at-flip-obj-preserves-h.md)
- [A product basis for the tensor product of free modules](../../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Interchanging the two factors of a tensor product](../../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md)

## Expansion

- Describe the Morse differential by signed counts and compare rational Morse homology with singular homology. Separate scalar extension of cycles and boundaries from the use of the chain automorphism.
- Isolate the implication of the homotopy identity for linear relations among the images. Treat the construction of the four maps as a separate problem.

## Sources

- B. Filippenko and K. Wehrheim, [*A polyfold proof of the Arnold conjecture*](https://par.nsf.gov/servlets/purl/10335704), Selecta Math. (N.S.) 28 (2022), article 11, Theorem 1.3 and the proof of Theorem 1.1, pp. 3–4, especially (2); §2, p. 6; Definition 3.1, p. 7; §3.2, (4)–(6), p. 8; §4, p. 11.
