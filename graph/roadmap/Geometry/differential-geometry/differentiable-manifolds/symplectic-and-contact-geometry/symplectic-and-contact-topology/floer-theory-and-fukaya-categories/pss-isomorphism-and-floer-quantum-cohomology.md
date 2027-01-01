# Piunikhin–Salamon–Schwarz isomorphism

The Piunikhin–Salamon–Schwarz isomorphism identifies the Hamiltonian Floer homology of a closed symplectic manifold with its singular (and quantum) homology over the Novikov ring, intertwining the pair-of-pants product with the quantum product.

Let $(M, \omega)$ be a closed $2n$-dimensional symplectic manifold ($n \ge 1$) (semipositive for classical transversality, or arbitrary over $\mathbb Q$ using virtual perturbations), let $(H, J)$ be a regular Floer pair, and let $(f, g)$ be a Morse–Smale pair on $M$.

Counting rigid **spiked planes** — pairs consisting of a negative Morse gradient half-line $\gamma : (-\infty, 0] \to M$ of $-\nabla f$ from a critical point $p \in \operatorname{Crit}(f)$ (of Morse index $k$) to $\gamma(0) = u(+\infty)$ and a smooth finite-energy solution $u : \mathbb R \times S^1 \to M$ of the $s$-cutoff Floer equation $\partial_s u + J_t(u)(\partial_t u - \beta(s) X_{H_t}(u)) = 0$ (where $\beta(s) = 1$ for $s \le 0$ and $\beta(s) = 0$ for $s \ge 1$) converging to a capped $1$-periodic orbit $\tilde x$ as $s \to -\infty$ and extending smoothly across the holomorphic end $s \to +\infty$ (dimension $k + (2n - |\tilde x|) - 2n = k - |\tilde x|$) — defines a degree-preserving chain map $\Phi : CM_*(f, g; \Lambda_\omega) \to CF_*(H, J; \Lambda_\omega)$. Reversing the cutoff ($\beta(s) = 0$ for $s \le -1$, $\beta(s) = 1$ for $s \ge 0$, with $u(-\infty) = \gamma(0)$ on a forward $-\nabla f$ half-line to $p$, dimension $|\tilde x| + (2n - k) - 2n = |\tilde x| - k$) defines the reverse chain map $\Psi : CF_*(H, J; \Lambda_\omega) \to CM_*(f, g; \Lambda_\omega)$.

The induced homomorphism

$$
\mathrm{PSS} : H_*(M; \Lambda_\omega) \xrightarrow{\;\sim\;} HF_*(H, J; \Lambda_\omega)
$$

is an isomorphism of graded $\Lambda_\omega$-modules (with inverse built from opposite-cutoff spiked planes), and under Poincaré duality it is a ring isomorphism between small quantum cohomology $(QH^*(M; \Lambda_\omega), *)$ and Hamiltonian Floer cohomology equipped with the pair-of-pants product.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Global tame and compatible almost complex structures on symplectic manifolds](../pseudoholomorphic-curves-and-gromov-witten-theory/tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Cⁿ Riemannian metric on a vector bundle](../../../vector-bundles/smooth-vector-bundles/cn-riemannian-metric-on-a-vector-bundle.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)
- [Symplectic action functional and Floer's equation](symplectic-action-functional-and-floer-equation.md)
- [Conley–Zehnder index and Fredholm index of Floer cylinders](conley-zehnder-index-and-floer-fredholm-theory.md)
- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Genus-zero Gromov–Witten invariants and quantum cohomology](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)
- [Chain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/chain-complex.md)
- [Singular homology functor](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Genus-zero Gromov–Witten invariants and quantum cohomology](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)
- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)
- [Gromov compactness theorem](../pseudoholomorphic-curves-and-gromov-witten-theory/compactness-of-stable-holomorphic-maps.md)
- [Removal of singularities for $J$-holomorphic curves](../pseudoholomorphic-curves-and-gromov-witten-theory/removal-of-singularities-for-j-holomorphic-curves.md)
- [Homotopy equivalence of homological complexes](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Homotopic complex maps induce equal homology maps](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homotopies-and-cones-of-chain-maps/homotopic-complex-maps-induce-equal-homology-maps.md)
- [Homology isomorphism of a chain homotopy equivalence](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homotopies-and-cones-of-chain-maps/homology-isomorphism-of-a-chain-homotopy-equivalence.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ \[M\] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../../../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)

## Expansion

- The Morse complex and its homology comparison with singular homology over $\Lambda_\omega$.
- Transversality, compactness and orientations for the two spiked-plane moduli problems.
- The chain-map identities for $\Phi$ and $\Psi$.
- The homotopies from $\Psi\circ\Phi$ and $\Phi\circ\Psi$ to the respective identities.
- Compatibility of the pair-of-pants and small quantum products.

## Sources

- S. Piunikhin, D. Salamon, and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum cohomology*, in *Contact and Symplectic Geometry*, Publ. Newton Inst. 8, Cambridge University Press, 1996, 171–200, doi:10.1017/CBO9780511526350.008 (not read; unverified).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, doi:10.1090/coll/052, §12.1 (The PSS isomorphism and quantum cohomology) (not read; unverified).
