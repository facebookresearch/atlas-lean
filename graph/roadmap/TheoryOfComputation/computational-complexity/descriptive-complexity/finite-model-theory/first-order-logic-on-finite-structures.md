# First-order logic on finite structures and the queries it defines

A *finite relational signature* $\sigma$ is a finite set of relation symbols, each with an arity $r \ge 1$. A *finite $\sigma$-structure* $\mathfrak A$ consists of a nonempty finite universe $A$ and, for each symbol $R$ of arity $r$, a relation $R^{\mathfrak A} \subseteq A^r$; it is a structure in the sense of [interpretations of a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md) for the language with these relation symbols and no function symbols. An *ordered* signature contains a binary symbol $<$, and an *ordered structure* is one in which $<^{\mathfrak A}$ is a strict linear order of $A$.

The *first-order formulas* over $\sigma$ are built from the atomic formulas $x = y$ and $R(x_1, \dots, x_r)$, for variables $x, y, x_i$, with $\neg$, $\wedge$, $\vee$, $\exists x$ and $\forall x$. For an assignment $s$ of elements of $A$ to the variables, $\mathfrak A \models \varphi[s]$ is defined by recursion on $\varphi$: $x = y$ holds if $s(x) = s(y)$, $R(x_1, \dots, x_r)$ holds if $(s(x_1), \dots, s(x_r)) \in R^{\mathfrak A}$, the connectives have their Boolean meaning, and $\exists x\, \varphi$ (respectively $\forall x\, \varphi$) holds if $\varphi$ holds for some (respectively every) assignment that differs from $s$ at most at $x$. A *sentence* is a formula without free variables; its truth does not depend on $s$.

A *Boolean query* on a class $\mathcal K$ of finite $\sigma$-structures is a subclass of $\mathcal K$ that contains, with every structure, all structures isomorphic to it. A sentence $\varphi$ *defines* the query $\{\mathfrak A \in \mathcal K : \mathfrak A \models \varphi\}$; such a class is closed under isomorphism, since isomorphic structures satisfy the same formulas under corresponding assignments. A query is *first-order definable* on $\mathcal K$ if some sentence defines it.

## Depends on

- [Interpreting a first-order language](../../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md), for the truth of a sentence

## Related results

- [First-order satisfaction is invariant under isomorphism](first-order-satisfaction-is-invariant-under-isomorphism.md), the reason why a sentence defines a Boolean query
- [A first-order sentence describes a finite structure up to isomorphism](a-sentence-describes-a-finite-structure-up-to-isomorphism.md), with the closure of the definable queries under Boolean operations

## Expansion

The definitions are those of Libkin for finite relational vocabularies. He also allows constant symbols: the terms are then the variables and the constant symbols, a structure interprets each constant symbol as an element, and an isomorphism preserves these elements. The invariance of satisfaction under isomorphisms and the first facts on definable queries have pages, listed above.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author copy), <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>: Definition 2.1 (vocabularies and structures, pp. 13–14), Definition 2.2 (terms, formulas, free variables and the semantics, pp. 14–15), Definition 2.7 (queries, closure under isomorphism, Boolean queries and definability, p. 17), and Section 6.1 (p. 87), where an order relation belongs to the vocabulary of some structures and not of others.
