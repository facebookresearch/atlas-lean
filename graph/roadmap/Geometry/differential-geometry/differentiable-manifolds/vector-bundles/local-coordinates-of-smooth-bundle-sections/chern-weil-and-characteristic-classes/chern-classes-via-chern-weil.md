# Chern classes via Chern–Weil theory

For a smooth complex vector bundle $E \to M$ of rank $r$ with connection $\nabla$, the homogeneous components of $\det(I + \frac{i}{2\pi} F_\nabla)$ represent real cohomology classes $c_k(E) \in H^{2k}_{\mathrm{dR}}(M)$ that are natural, vanish for $k > r$, obey the Whitney sum formula, and agree with the real images of integral Chern classes.

Let $E \to M$ be a smooth complex vector bundle of rank $r \ge 1$ over a smooth manifold $M$ without boundary, and choose any smooth connection $\nabla$ on $E$ with curvature $F_\nabla \in \Omega^2(M; \operatorname{End}(E))$. Expand the invariant polynomial

$$\det\!\left(I + \frac{i}{2\pi} F_\nabla\right) = 1 + c_1(\nabla) + c_2(\nabla) + \cdots + c_r(\nabla), \qquad c_k(\nabla) \in \Omega^{2k}(M; \mathbb{C}).$$

Then:

1. (**Reality and cohomology.**) Choosing a Hermitian metric and compatible unitary connection makes $i F_\nabla$ Hermitian, so each Chern class $c_k(E) = [c_k(\nabla)]$ lies in the real de Rham cohomology $H^{2k}_{\mathrm{dR}}(M)$ (with $c_0(E) = 1$ and $c_k(E) = 0$ for $k > r$).
2. (**Naturality and Whitney sum.**) $c(f^* E) = f^* c(E)$ for any smooth map $f : N \to M$, and $c(E \oplus F) = c(E) \smile c(F)$ for the total Chern class $c(E) = \sum_{k=0}^r c_k(E)$.
3. (**Normalization.**) For the tautological line bundle $\mathcal{O}(-1) \to \mathbb{CP}^1$, $\int_{\mathbb{CP}^1} c_1(\mathcal{O}(-1)) = -1$, so $c_k(E)$ coincides with the real image of the topological Chern class under the de Rham isomorphism.

## Depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [De Rham's theorem](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [De Rham's theorem](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C, pp. 306–309.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969, Ch. XII, §3.
