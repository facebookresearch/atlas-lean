# Membership in a set tree

For a positive universe index $i$, define the proposition-valued membership relation $\in_i$ on $W_i$ as follows. For $x:W_i$, $A:\mathcal U_i$, and $f:A\to W_i$,

$$
x\in_i\operatorname{sup}_i(A,f)
\quad\Longleftrightarrow\quad
\exists a:A\; x\sim_i f(a).
$$

Here $\sim_i$ is extensional equality of set trees, and the existential quantifier forms a proposition in the host’s impredicative sort $\mathrm{Prop}$.

## Depends on

- [The type of well-founded set trees](type-indexed-set-trees.md)
- [Extensional equality of set trees](set-tree-extensional-equality.md)

## Proof depends on

None.

## Sources

- Benjamin Werner, “Sets in Types, Types in Sets,” Theoretical Aspects of Computer Software (TACS 1997), 1997, [author’s 1997 PDF](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), §4.2 (definition of membership).
