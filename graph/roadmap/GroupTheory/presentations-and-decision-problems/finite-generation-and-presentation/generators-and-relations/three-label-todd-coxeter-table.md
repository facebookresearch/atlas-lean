# The three-coset Todd–Coxeter example

Let $G=\langle a,b,c\mid a^3,b^2,c^2,cba\rangle$ and let $H=\langle c\rangle$. Let $G/H$ denote the set of left cosets $gH=\{gh:h\in H\}$, with base point $H$ and action $x\cdot(gH)=(xg)H$. There is a bijection $G/H\to\{1,2,3\}$ sending $H,aH,a^2H$ to $1,2,3$, respectively. Under this bijection the actions of $a,b,c$ are the permutations $(1\,2\,3)$, $(1\,2)$, and $(2\,3)$, respectively, with unlisted labels fixed. Thus these permutations, with base point $1$, give the complete pointed coset table of this action for the subgroup word $c$. In particular, $[G:H]=3$, and the action homomorphism $G\to S_3$, where $S_3$ is the group of all permutations of $\{1,2,3\}$ under composition, is an isomorphism.

## Depends on

- [Complete pointed coset table](complete-coset-table.md)
- [Group given by generators and relations](presented-group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Action of a monoid or a group on a set](../../../permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](universal-property-of-presented-groups.md)

## Sources

- J. S. Milne, Group Theory, author-hosted course notes, version 4.01 (2025), Chapter 4, “The Todd-Coxeter algorithm,” worked example on pp. 70–71, https://www.jmilne.org/math/CourseNotes/GT.pdf.
