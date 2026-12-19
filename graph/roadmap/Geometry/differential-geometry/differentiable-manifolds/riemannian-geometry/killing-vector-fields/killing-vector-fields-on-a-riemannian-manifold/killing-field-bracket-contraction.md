# Bracket contraction for a Killing field

**Lemma (Paulin, Exercise E.71(1)).** Let $(M,g)$ be a smooth finite-dimensional Riemannian manifold with Levi-Civita connection $\nabla$. Let $X$ be a smooth Killing field and $V$ any smooth vector field on $M$. Writing $[V,X]$ for their Lie bracket and $\langle\cdot,\cdot\rangle$ for the metric pairing, one has pointwise

$$
\langle \nabla_{[V,X]}X,V\rangle
=\langle \nabla_XV,\nabla_VX\rangle-\langle \nabla_VX,\nabla_VX\rangle.
$$

By skew-adjointness of the covariant derivative of $X$, the left side is $-\langle [V,X],\nabla_VX\rangle$. Substitute the torsion-free identity $[V,X]=\nabla_VX-\nabla_XV$ and expand the pairing.

## Depends on

- [Killing vector field](is-killing-vector-field.md)

## Proof depends on

- [Killing's equation on the diagonal](inner-levi-civita-connection-self.md), polarized to obtain skew-adjointness of $v\mapsto\nabla_v X$.
- [Metric compatibility and zero torsion of the canonical connection](../../levi-civita-connection/canonical-connection-laws.md) for the torsion-free identity.

## Sources

- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, §3.8, Exercise E.71(1), p. 363, first identity.
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), §18.4, Proposition 18.10(3) and its proof, p. 543, for skew-adjointness and the torsion-free identity.
