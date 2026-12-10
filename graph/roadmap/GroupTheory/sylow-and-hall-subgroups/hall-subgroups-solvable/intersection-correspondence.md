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

## Expansion

The correspondence is Proposition B.8 in the cited source.

## Sources

- D. J. Rosenbaum, [*Breaking the $n^{\log n}$ Barrier for Solvable-Group Isomorphism*](https://arxiv.org/pdf/1205.0642v6), arXiv:1205.0642v6 (extended version of the SODA 2013 paper), Appendix B.1, Proposition B.8, p. 31, with the convention of Definition B.3 on p. 30.
