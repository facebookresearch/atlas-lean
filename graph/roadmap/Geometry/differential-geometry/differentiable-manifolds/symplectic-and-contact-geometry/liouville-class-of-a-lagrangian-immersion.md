# The Liouville class of a Lagrangian immersion

Let $Q$ and $L$ be smooth real manifolds without boundary of the same dimension $n\ge 1$. Write $\pi:T^*Q\to Q$ for the cotangent projection and $\lambda$ for the tautological one-form, so $\lambda_a(v)=a(d\pi_a(v))$ for $a\in T^*Q$ and $v\in T_a(T^*Q)$. Let $i:L\to T^*Q$ be a smooth immersion: its differential is injective at every point. Assume also that $i^*(d\lambda)=0$, the Lagrangian condition.

Then the one-form $i^*\lambda$ on $L$ is closed:

$$
d(i^*\lambda)=0.
$$

Its class $[i^*\lambda]\in H^1_{\mathrm{dR}}(L;\mathbb R)$ is called the **Liouville class** of the immersion. The form lives on $L$; neither an embedding $i$ nor a diffeomorphism $\pi\circ i$ is required.

## Depends on

- [Immersions](../differential-topology/immersions/immersion/immersion.md)
- [Canonical symplectic structure on a cotangent bundle](symplectic-and-contact-topology/linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](symplectic-and-contact-topology/linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Smooth one-forms](weinstein-conjecture/one-form.md)
- [Exterior derivative of a one-form](weinstein-conjecture/is-exterior-derivative.md)
- [Differential of a smooth map at a point, acting on derivations](../tangent-spaces-and-point-derivations/differential-smooth-map.md)
- [De Rham complex and de Rham cohomology](../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- Naturality under smooth pullback: for a smooth map $f$ and a smooth one-form $\eta$ on its target, $d(f^*\eta)=f^*(d\eta)$ (Paulin, Theorem 2.30, (49), p. 179). The manifold comparison in charts is still needed.
- [Calculus of real differential forms up to a smooth boundary](../differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/boundary-form-c1-calculus-2.md), for the coordinate expression for exterior differentiation on the interior

## Expansion

Establish naturality of exterior differentiation for pullback by a smooth map, including immersions with self-intersections. Reconcile the sign of the canonical symplectic form $-d\lambda$ with the convention $d\lambda$ in the action integral problem. Keep closedness separate from the existence of a global primitive.

## Sources

- S. Bates and A. Weinstein, [*Lectures on the Geometry of Quantization*](https://math.berkeley.edu/~alanw/GofQ.pdf), Berkeley and Institut Henri Poincaré lecture notes (1992 and 1994), authors’ PDF of 9 November 2005, §3.2, p. 28 (tautological form and sign), p. 29 after Lemma 3.23 (pullback sign) and p. 30 between Examples 3.27 and 3.28 (closedness and the Liouville class for immersions).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2 AAG, 2026–27, PDF dated 10 December 2026, Theorem 2.30, pp. 178–179, equation (49) (pullback and exterior differentiation).
