# Presentations of the dihedral group

Let $n \in \mathbb{N}$ and let $D_n$ be the dihedral group, of order $2n$ for $n \ge 1$ and infinite for $n = 0$, with elements $r_i,s_i$ for $i\in\mathbb{Z}/n\mathbb{Z}$ and $r_ir_j=r_{i+j}$, $r_is_j=s_{j-i}$, $s_ir_j=s_{i+j}$, $s_is_j=r_{j-i}$. Then $a\mapsto r_1$, $b\mapsto s_0$ defines an isomorphism

$$
D_n\cong\langle a,b\mid a^n,\ b^2,\ baba\rangle ,
$$

and $x\mapsto s_0$, $y\mapsto s_1$ defines an isomorphism $\langle x,y\mid x^2,\ y^2,\ (xy)^n\rangle\cong D_n$. In particular the elements $1,a,\dots,a^{n-1},b,ab,\dots,a^{n-1}b$ of $\langle a,b\mid a^n,b^2,baba\rangle$ are pairwise distinct.

## Expansion

Statement prerequisites:

- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the displayed isomorphisms

- [Group given by generators and relations](presented-group.md)
- [Dihedral group](../../../group-basics/products-and-standard-examples/dihedral-group.md)

Proof prerequisites:

- [Homomorphisms out of a presented group (von Dyck's theorem)](universal-property-of-presented-groups.md)

Milne and Löh state these presentations for $n \ge 3$; the statement for every $n \in \mathbb{N}$ is proved here.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, Example 2.9 and Exercise 2-6(a).
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 1.2.20.
