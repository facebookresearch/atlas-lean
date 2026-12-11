# Homomorphisms of cellular automata

Let $A$ and $B$ be finite alphabets and let $L=\mathbb M^d$, where $d\ge 1$ and $\mathbb M$ is $\mathbb N=\{0,1,\ldots\}$ or $\mathbb Z$. On a full shift the spatial shifts are $(\sigma_u c)_v=c_{u+v}$ for $u,v\in L$. A cellular automaton is a continuous self-map commuting with every spatial shift; configurations carry the product of the discrete topologies.

A *homomorphism* from $(A^L,F)$ to $(B^L,G)$ is a continuous map $H:A^L\to B^L$ such that $H\circ F=G\circ H$. A surjective homomorphism is a *factor map*: $G$ is a factor of $F$. An injective homomorphism is an *embedding*: $F$ is a subsystem of $G$. A bijective homomorphism is a *conjugacy*. In each case *strong* means that $H\circ\sigma_u=\sigma_u\circ H$ for every $u\in L$.

## Depends on

- [Configurations and translation shifts](../group-foundations/group-configurations.md)
- [Subshifts over monoids and groups](../group-foundations/subshifts-on-groups.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Local rules on the one-sided full shift](one-sided-local-rules.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §§2.1–2.2, spatial shifts, cellular automata and strong homomorphisms.
- J. Jalonen and J. Kari, “Conjugacy of One-Dimensional One-Sided Cellular Automata is Undecidable,” *SOFSEM 2018*, LNCS 10706, pp. 227–238, [doi:10.1007/978-3-319-73117-9_16](https://doi.org/10.1007/978-3-319-73117-9_16). [arXiv:1710.08111v1](https://arxiv.org/abs/1710.08111v1), §2, “Symbolic dynamics”: the directions of factor maps and embeddings.
