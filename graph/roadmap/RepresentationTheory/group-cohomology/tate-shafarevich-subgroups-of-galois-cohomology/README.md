# Tate–Shafarevich subgroups of Galois cohomology

Let $K$ be a field and $(L_v)_{v∈I}$ a family of field extensions of $K$ indexed by a set $I$. Write $G_F$ for the absolute Galois group of a field $F$. Let $A$ be a topological abelian group on which $G_K$ acts by continuous additive maps, with no continuity assumed in the Galois variable. For each natural number $n$, the Tate–Shafarevich subgroup of the continuous cohomology group $H^n(G_K,A)$ consists of the classes whose restrictions to $H^n(G_{L_v},A)$ vanish for every $v∈I$. It is the intersection of the kernels of these restriction maps, so for empty $I$ it is all of $H^n(G_K,A)$.

## Idea

Adding a field extension to the family intersects the old subgroup with one more restriction kernel. The new restriction can detect a previously undetected class, so the subgroup can shrink but cannot grow.

## Statements

- [The common kernel of restriction maps](the-common-kernel-of-restriction-maps.md) — `ContinuousCohomology.tateShafarevich`.
