# From a system of complements to a Sylow basis

Let $G$ be a finite group admitting a Sylow system of complements, and put $\pi(G)=\{p:p\text{ is prime and }p\mid |G|\}$. There is a bijection from its Sylow systems $(H_p)_{p\in\pi(G)}$ to its Sylow bases $(P_p)_{p\in\pi(G)}$. The $p$-component is obtained by omitting the $p$-complement and intersecting the others:

$$
P_p=\bigcap_{q\in\pi(G),\ q\ne p} H_q.
$$

An intersection with no factors is taken in $G$, so its value is $G$.

## Depends on

- [Sylow systems of complements](system.md)
- [Sylow bases of finite groups](basis.md)
- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md)
- [Hall π-subgroups](../hall-subgroups/is-hall-pi-subgroup-4.md)

## Proof depends on

- [Hall’s solvability criterion using Sylow complements](complement-criterion.md)

## Expansion


Gerhards gives the intersection formula for solvable groups; Rosenbaum states the bijectivity of the correspondence.

The formula also gives a [deterministic polynomial-time construction of a Sylow basis](computing-a-sylow-basis.md) once a [Sylow system has been computed](computing-a-sylow-system.md). The proof of the correspondence still needs to show that the intersections form a Sylow basis and that every Sylow basis comes from exactly one system.

## Sources

- L. Gerhards, [*Group-theoretical investigations on computers II*](https://www.numdam.org/item/AST_1976__38-39__91_0.pdf), Astérisque 38–39 (1976), §1.5.1, p. 95 (the intersection formula).
- D. J. Rosenbaum, [*Breaking the $n^{\log n}$ Barrier for Solvable-Group Isomorphism*](https://arxiv.org/pdf/1205.0642v6), arXiv:1205.0642v6 (11 December 2013), Appendix B.1, Definition B.3, p. 30, and Proposition B.8, p. 31 (bijectivity).
