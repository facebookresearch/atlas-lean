# Coxeter matrix, Coxeter group and Coxeter system

A **Coxeter matrix** on a set $B$ is a symmetric matrix $M=(m_{ij})_{i,j\in B}$ of natural numbers with $m_{ii}=1$ for all $i$ and $m_{ij}\ne1$ for $i\ne j$. The entry $m_{ij}=0$ plays the role of $m_{ij}=\infty$: the relator $(s_is_j)^0$ is trivial, so no relation between $s_i$ and $s_j$ is imposed. The **Coxeter group** of $M$ is the presented group

$$
W(M)=\bigl\langle (s_i)_{i\in B}\ \bigm|\ (s_is_j)^{m_{ij}}\ (i,j\in B)\bigr\rangle ,
$$

in which $s_i^2=1$ because $m_{ii}=1$. A **Coxeter system** with matrix $M$ on a group $W$ is an isomorphism $W\cong W(M)$; the images of the $s_i$ are the simple reflections of $W$, and $W$ is a **Coxeter group** if it admits a Coxeter system for some Coxeter matrix.

## Background

- [Artin group](../../braid-and-artin/artin-groups/artin-group.md): the Artin group of a Coxeter matrix drops the relations $s_i^2=1$.

## Sources

- At the Mathlib revision below, `IsCoxeterGroup` and `CoxeterSystem.simple` in `Mathlib.GroupTheory.Coxeter.Basic` define being a Coxeter group and the simple reflections, respectively.
- Mathlib, [`CoxeterSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Basic.lean#L156 "CoxeterSystem").
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, "Coxeter groups" (definition with $m:S\times S\to\mathbb{N}\cup\{\infty\}$ and Examples 2.12–2.15).
