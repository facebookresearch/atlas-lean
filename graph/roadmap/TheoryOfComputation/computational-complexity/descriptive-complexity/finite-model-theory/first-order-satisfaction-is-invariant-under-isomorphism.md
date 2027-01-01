# First-order satisfaction is invariant under isomorphism

Let $\sigma$ be a relational signature, let $\mathfrak A$ and $\mathfrak B$ be $\sigma$-structures with nonempty universes $A$ and $B$, finite or not. Satisfaction in them is defined by the same recursion on the formula as for [finite structures](first-order-logic-on-finite-structures.md), with assignments and quantifiers over the given universe. Let $h:A\to B$ be an injective map such that $(a_1,\dots,a_r)\in R^{\mathfrak A}$ if and only if $(h(a_1),\dots,h(a_r))\in R^{\mathfrak B}$, for every symbol $R\in\sigma$ of arity $r$ and all $a_1,\dots,a_r\in A$. Let $\varphi$ be a first-order formula over $\sigma$ and $s$ an assignment of elements of $A$ to the variables.

1. If $\varphi$ has no quantifiers, then $\mathfrak A\models\varphi[s]$ if and only if $\mathfrak B\models\varphi[h\circ s]$.
2. If $h$ is also surjective, that is, an isomorphism, then this holds for every first-order formula $\varphi$.

Items 1 and 2 are the relational case of two facts in Mathlib, named below. This page states their consequences for sentences, queries and definable sets of tuples. Isomorphic structures satisfy the same sentences, and for every class $\mathcal K$ of finite $\sigma$-structures and every sentence $\varphi$ the class $\{\mathfrak A\in\mathcal K:\mathfrak A\models\varphi\}$ contains with every structure all structures in $\mathcal K$ that are isomorphic to it. For a formula with the free variables $x_1,\dots,x_k$ an isomorphism maps the set of the $k$-tuples that satisfy it in $\mathfrak A$ onto the corresponding set in $\mathfrak B$. In particular this set is invariant under the automorphisms of $\mathfrak A$.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md), for the formulas and their satisfaction

## Proof depends on

- `FirstOrder.Language.BoundedFormula.IsQF.realize_embedding` in Mathlib, for item 1: embeddings of structures preserve and reflect quantifier-free formulas. Main uses it in the module `MathlibExt.ModelTheory.Morley.ElementaryChain`
- `FirstOrder.Language.StrongHomClass.realize_formula` in Mathlib, for item 2, applied to an isomorphism of structures. Main uses it in the module `CSLibExt.Logics.FirstOrder.Completeness`
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md), for sentences and for tuples

## Related results

- [A first-order sentence describes a finite structure up to isomorphism](a-sentence-describes-a-finite-structure-up-to-isomorphism.md)

## Expansion

Compare the consequences for queries with the book cited below and give the place.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Chapter 2 (not read; unverified): background, for first-order formulas and queries on finite structures.
- The statement for relational signatures with named variables, the consequences and the proof are derived here.
