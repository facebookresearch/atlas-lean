# Seidel's long exact triangle for Lagrangian Dehn twists

In the split-closed derived exact Fukaya category of a Liouville manifold, the geometric Dehn twist along a framed Lagrangian sphere agrees up to isomorphism with the algebraic spherical twist cone on that sphere.

Let $(\widehat W, \widehat\lambda)$ be a $2n$-dimensional Liouville manifold ($n \ge 1$) with $2c_1(\widehat W) = 0$, let $S \subset \widehat W$ be a compact exact Lagrangian sphere equipped with a framing (identification $S \cong S^n$ fixing a Weinstein neighborhood $T^*_{\le \varepsilon} S^n \hookrightarrow \widehat W$) and brane structure, and let $\tau_S \in \operatorname{Symp}^c(\widehat W)$ denote the compactly supported **generalized Dehn twist** along $S$.

Then for every compact exact Lagrangian brane $L \in \operatorname{Ob}(\mathcal F(\widehat W))$, there is a distinguished exact triangle in $D^\pi \mathcal F(\widehat W)$:

$$
HF^*(S, L) \otimes_{\mathbb K} S \xrightarrow{\;\mathrm{ev}\;} L \longrightarrow \tau_S(L) \longrightarrow \bigl(HF^*(S, L) \otimes_{\mathbb K} S\bigr)[1],
$$

where $\mathrm{ev}$ is the canonical evaluation morphism. Consequently, the geometric autoequivalence induced by $\tau_S$ is naturally isomorphic to the algebraic spherical twist functor $T_S(L) = \operatorname{Cone}(CF^*(S, L) \otimes S \xrightarrow{\mathrm{ev}} L)$.

## Depends on

- [The exact Fukaya $A_\infty$-category and Stasheff relations](exact-fukaya-category-and-a-infinity-relations.md)
- [Twisted complexes over an $A_\infty$-category](../a-infinity-structures-and-homological-perturbation/a-infinity-twisted-complexes.md)
- [Weinstein's Lagrangian neighborhood theorem](../linear-and-local-symplectic-geometry/weinstein-lagrangian-neighborhood-theorem.md)

## Proof depends on

- [The exact Fukaya $A_\infty$-category and Stasheff relations](exact-fukaya-category-and-a-infinity-relations.md)
- [Twisted complexes over an $A_\infty$-category](../a-infinity-structures-and-homological-perturbation/a-infinity-twisted-complexes.md)
- [Weinstein's Lagrangian neighborhood theorem](../linear-and-local-symplectic-geometry/weinstein-lagrangian-neighborhood-theorem.md)

## Expansion

An expansion of Seidel's exact triangle breaks into:

- **Model Dehn twist on $T^*S^n$:** constructing the compactly supported exact symplectomorphism $\tau_S$ via the geodesic flow on the unit cotangent bundle and extending its grading and Spin brane structure;
- **Lefschetz fibration with a single nodal fiber:** building the symplectic Lefschetz fibration $E \to \mathbb C$ with regular fiber $\widehat W$ and vanishing cycle $S$, whose monodromy around infinity is $\tau_S$;
- **Counting pseudoholomorphic sections over the base disk:** constructing the morphism $c \in CF^0(L, \tau_S(L))$ and null-homotopy of $c \circ \mathrm{ev}$ by counting holomorphic sections with moving Lagrangian boundary conditions along a vanishing thimble;
- **Algebraic exactness criterion (Seidel Lemma 3.7):** verifying the acyclicity of the resulting $3$-term twisted complex via a fiberwise action filtration as $L$ degenerates near $S$.

## Sources

- P. Seidel, *A long exact sequence for symplectic Floer cohomology*, Topology 42 (2003), 1003–1063, Theorem 1, [doi:10.1016/s0040-9383(02)00028-9](https://doi.org/10.1016/s0040-9383(02)00028-9).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, Theorem 17.16 (Exact triangle for Dehn twists), [doi:10.4171/063](https://doi.org/10.4171/063).
