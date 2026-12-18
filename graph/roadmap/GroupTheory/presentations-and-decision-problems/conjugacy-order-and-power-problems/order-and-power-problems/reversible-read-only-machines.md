# Group of reversible read-only lattice machines

Let $d\ge 1$ be an integer, let $A$ be a finite nonempty tape alphabet, and let $Q$ be a finite nonempty state set. A configuration is a triple $(x,q,h)$ with tape $x\colon\mathbb{Z}^d\to A$, state $q\in Q$, and head position $h\in\mathbb{Z}^d$. A read-only local rule consists of a finite set $E\subseteq\mathbb{Z}^d$ and a function $f\colon A^E\times Q\to Q\times\mathbb{Z}^d$, where $A^E$ is the set of functions from $E$ to $A$. At $(x,q,h)$, set $p(e)=x(h+e)$ for $e\in E$. If $f(p,q)=(q',v)$, the new configuration is $(x,q',h+v)$. The group of reversible read-only lattice machines consists of the resulting configuration maps that have a two-sided inverse given by a read-only local rule on the same configuration space. The group operation is composition.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Sources

- S. Barbieri, J. Kari and V. Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118; arXiv:2303.17270v1, Section 2.1 and Definition 3.3.
