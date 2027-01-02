# The common complements of two frame axes form a group

Let $\mathbf a$ be a $4$-frame in a modular lattice $L$. Write $G(L,\mathbf a)$ for the set of $g\in L$ satisfying $g\vee a_1=g\vee a_2=a_1\vee a_2$ and $g\wedge a_1=g\wedge a_2=a_\bot$. This set is a group with identity $a_{12}$ and the following multiplication. For $x\in G(L,\mathbf a)$ put $u(x)=(x\vee a_{23})\wedge(a_1\vee a_3)$ and $v(x)=(u(x)\vee a_{12})\wedge(a_2\vee a_3)$. For $x,y\in G(L,\mathbf a)$ the product in that order is

$$x*y=\bigl(((y\vee v(x))\wedge(a_1\vee a_3))\vee a_{23}\bigr)\wedge(a_1\vee a_2).$$

In particular, the operation is closed and associative, and each element has a two-sided inverse.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-lattice-frame.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler, "On the consistency problem for modular lattices and related structures", International Journal of Algebra and Computation 26(8) (2016), 1573–1595, doi:10.1142/S0218196716500697; arXiv:1607.03315v1, Section 3, Lemma 6(iii)(a), pp. 6–8.
