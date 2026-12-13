# The constant line and its augmentation complement

Let a finite group $G$ act on a nonempty finite set $X$, and let $\mathbb C[X]$ be the complex vector space with basis $(e_x)_{x\in X}$, realized as $X\to\mathbb C$ with $e_x$ the coordinate basis functions. The action is $g\cdot e_x=e_{gx}$, or equivalently $(g\cdot f)(x)=f(g^{-1}\cdot x)$.

The vector $\sum_{x\in X}e_x$, represented by the constant-one function, spans a line $L$. The map $\mathbb C\to L$ given by $c\mapsto\sum_{x\in X}c e_x$ is a complex-linear equivalence intertwining the trivial representation with this action.

The augmentation submodule $A$ consists exactly of the vectors $\sum_{x\in X}a_xe_x$ with $\sum_{x\in X}a_x=0$. It is $G$-invariant and is a direct complement to $L$: $\mathbb C[X]=L\oplus A$.

## Sources

- D. Chua, [*Part II — Representation Theory*](https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf), Lent 2016, notes based on lectures by S. Martin, §7, first lemma after the definition of the permutation character, p. 32.
- A. Singh, *Representation Theory of Finite Groups*, arXiv:1001.0462v2, Exercise 12.14(3), p. 61.
