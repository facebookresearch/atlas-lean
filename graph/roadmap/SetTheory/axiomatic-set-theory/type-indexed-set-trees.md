# The type of well-founded set trees

In the Calculus of Inductive Constructions, let $i\ge 1$ be a universe index and let $\mathcal U_i$ and $\mathcal U_{i+1}$ be consecutive universes in its cumulative predicative hierarchy, with $\mathcal U_i : \mathcal U_{i+1}$. Define $W_i : \mathcal U_{i+1}$ inductively by a single constructor: for each type $A : \mathcal U_i$ and each function $f:A\to W_i$, there is a tree $\operatorname{sup}_i(A,f):W_i$. Its immediate subtrees are the values $f(a)$ indexed by the inhabitants $a$ of $A$. The index type may be empty, and distinct indices need not give distinct subtrees.

## Depends on

None.

## Proof depends on

None.

## Sources

- Benjamin Werner, “Sets in Types, Types in Sets,” Theoretical Aspects of Computer Software (TACS 1997), 1997, [author’s 1997 PDF](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), §§2.1–2.2 (universe and inductive-type conventions) and §4.1 (inductive definition of the tree type).
