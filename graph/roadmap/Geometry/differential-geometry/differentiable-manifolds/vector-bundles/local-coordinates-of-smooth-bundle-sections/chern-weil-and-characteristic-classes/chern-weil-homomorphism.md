# Chern–Weil homomorphism

Evaluating an $\operatorname{Ad}$-invariant degree-$k$ polynomial $P \in I^k(G)$ on the curvature two-form $F_\nabla$ of a $G$-connection yields a closed global $2k$-form $P(F_\nabla)$ whose de Rham cohomology class $[P(F_\nabla)] \in H^{2k}_{\mathrm{dR}}(M; \mathbb{K})$ is independent of the $G$-connection and natural under bundle pullbacks.

Let $\pi : E \to M$ be a smooth vector bundle with structure group $G$ (associated to a principal $G$-bundle $Q \to M$) over a smooth manifold $M$ without boundary, and let $\nabla$ be any smooth $G$-connection (compatible with the $G$-structure, so its local curvature takes values in $\mathfrak{g}$). For every $P \in I^k(G)$ ($k \ge 0$, over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), evaluating $P$ on $(F_\nabla, \dots, F_\nabla)$ in $G$-frames defines a global smooth $2k$-form $P(F_\nabla) \in \Omega^{2k}(M; \mathbb{K})$ by $\operatorname{Ad}$-invariance.

Then:

1. (**Closedness.**) $d(P(F_\nabla)) = 0$ on $M$ (by the Bianchi identity $d^\nabla F_\nabla = 0$ and infinitesimal $\operatorname{Ad}$-invariance).
2. (**Connection independence.**) For any two $G$-connections $\nabla_0, \nabla_1$ on $E$, $P(F_{\nabla_1}) - P(F_{\nabla_0}) = d(TP(\nabla_0, \nabla_1))$ for a transgression $(2k - 1)$-form $TP(\nabla_0, \nabla_1)$, so $[P(F_{\nabla_1})] = [P(F_{\nabla_0})]$ in $H^{2k}_{\mathrm{dR}}(M; \mathbb{K})$.
3. (**Homomorphism and naturality.**) The resulting **Chern–Weil homomorphism** $w_E$ from $I^*(G)$ to $H^{2*}_{\mathrm{dR}}(M; \mathbb{K})$ is a graded $\mathbb{K}$-algebra homomorphism satisfying $w_{f^* E}(P) = f^*(w_E(P))$ for every smooth map $f : N \to M$.

## Depends on

- [Curvature two-form and Bianchi identity of a bundle connection](curvature-two-form-and-bianchi-identity.md)
- [Ad-invariant polynomials on a Lie algebra](invariant-polynomials-on-lie-algebras.md)
- [De Rham complex and de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- [Curvature two-form and Bianchi identity of a bundle connection](curvature-two-form-and-bianchi-identity.md)
- [Ad-invariant polynomials on a Lie algebra](invariant-polynomials-on-lie-algebras.md)
- [Homotopy invariance of de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/homotopy-invariance-of-de-rham-cohomology.md)

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969, Ch. XII, §1, Theorem 1.1, pp. 296–298.
- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C, Lemma 1 and Main Theorem, pp. 298–304.
