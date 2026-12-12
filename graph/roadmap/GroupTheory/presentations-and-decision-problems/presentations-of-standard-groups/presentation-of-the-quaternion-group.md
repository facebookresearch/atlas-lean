# Presentation of the quaternion group

Let $\mathbb{H}=\mathbb{R}1\oplus\mathbb{R}i\oplus\mathbb{R}j\oplus\mathbb{R}k$ be Hamilton's quaternions, with the multiplication determined by $i^2=j^2=-1$ and $ij=k=-ji$, and let $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$ be the group formed by these eight elements under this multiplication. Then the assignment $a\mapsto i$, $b\mapsto j$ defines an isomorphism

$$
\langle a,b\mid a^4=1,\ b^2=a^2,\ b^{-1}ab=a^{-1}\rangle\ \cong\ Q_8 ,
$$

where a relation $w=w'$ stands for the relator $w\,w'^{-1}$.

*Formalization note.* The declaration fixes the coordinates $i=(0,1,0,0)$, $j=(0,0,1,0)$ and $k=(0,0,0,1)$ and realizes $Q_8$ as the subgroup of $\mathbb{H}^{\times}$ whose elements have exactly the eight quaternion values $\pm1,\pm i,\pm j,\pm k$.

## Expansion

Statement prerequisites:

- [Group given by generators and relations](../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

Proof prerequisites:

- [Homomorphisms out of a presented group (von Dyck's theorem)](../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 7, Example 7.56 (p. 119), with the quaternion group of Chapter 1, Example 1.18 (p. 14).
