# A finite group is presented by its multiplication table

Let $G$ be a finite group. Take the set $X=G$ as generators and, as relators in the free group on $X$, the set

$$
R=\{\,abc^{-1}\ :\ a,b,c\in G,\ ab=c\text{ in }G\,\}.
$$

Then $(X,R)$ is a presentation of $G$: the homomorphism $\langle X\mid R\rangle\to G$ that sends the generator $g$ to the element $g$, for each $g\in G$, is an isomorphism. In particular $G$ is finitely presented.

## Expansion

Statement prerequisites:

- [Group given by generators and relations](../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

Proof prerequisites:

- [Homomorphisms out of a presented group (von Dyck's theorem)](../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, Example 2.11 (p. 37).
- Mathlib proves that every finite group is finitely presented, through a different presentation, as an instance in `Mathlib.GroupTheory.FinitelyPresentedGroup`.
