# Extensional equality of set trees

For a positive universe index $i$, define a relation $\sim_i$ on $W_i$ by structural recursion on the first tree. For $A,B:\mathcal U_i$, $f:A\to W_i$, and $g:B\to W_i$, set

$$
\operatorname{sup}_i(A,f)\sim_i\operatorname{sup}_i(B,g)
\quad\Longleftrightarrow\quad
\bigl(\forall a:A\,\exists b:B\; f(a)\sim_i g(b)\bigr)
\;\land\;
\bigl(\forall b:B\,\exists a:A\; f(a)\sim_i g(b)\bigr).
$$

The relation and the quantifiers take values in the host’s impredicative sort of propositions $\mathrm{Prop}$. The definition matches immediate subtrees in both directions; it does not require an equality or a bijection between the index types.

## Depends on

- [The type of well-founded set trees](type-indexed-set-trees.md)

## Proof depends on

None.

## Sources

- Benjamin Werner, “Sets in Types, Types in Sets,” Theoretical Aspects of Computer Software (TACS 1997), 1997, [author’s 1997 PDF](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), §4.2 (recursive definition of equality).
