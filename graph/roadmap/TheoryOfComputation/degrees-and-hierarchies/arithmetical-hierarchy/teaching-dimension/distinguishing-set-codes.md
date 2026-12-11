# Codes for distinguishing sets

Fix an acceptable numbering $(W_e)_{e\in\mathbb N}$ of the computably enumerable sets and a computable pairing function. Write $L^e_j=\{x:\langle j,x\rangle\in W_e\}$ and $\mathcal L_e=\{L^e_j:j\in\mathbb N\}$; equal columns represent one member.

Let $D_u$ be the finite set of positions of the ones in the binary expansion of $u$ (in particular $D_0=\varnothing$). The set $\mathrm{DS}$ contains exactly the coded triples $\langle e,x,u\rangle$ satisfying

$$
\forall y\in\mathbb N,\qquad L^e_x\ne L^e_y\ \Longrightarrow\ L^e_x\cap D_u\ne L^e_y\cap D_u.
$$

Thus $D_u$ is the set of points of a teaching sample for $L^e_x$: label each point by its membership in the target.

## Depends on

- [Coding uniformly computably enumerable families](columns.md)
- [Teaching sets and teaching dimension](labelled-teaching-dimension.md)

## Proof depends on

None.

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): §2, canonical numbering of finite sets; §3, distinguishing sets before Definition 3; Definition 6.
