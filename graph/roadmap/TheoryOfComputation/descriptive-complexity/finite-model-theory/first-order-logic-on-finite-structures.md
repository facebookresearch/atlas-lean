# First-order logic on finite relational structures

A *vocabulary* $\sigma$ is a finite collection of relation symbols, each with an arity, and constant symbols. A $\sigma$-structure $\mathfrak A$ consists of a universe $A$ together with an interpretation of each constant symbol $c$ as an element $c^{\mathfrak A}\in A$ and of each $k$-ary relation symbol $P$ as a relation $P^{\mathfrak A}\subseteq A^k$. It is *finite* if $A$ is finite; $\mathrm{STRUCT}[\sigma]$ denotes the class of all finite $\sigma$-structures. In some structures an order relation on the universe is part of the vocabulary, and in others it is not.

**Formulae.** Fix a countably infinite set of variables. The terms are the variables and the constant symbols. The atomic formulae are $t_1=t_2$ and $P(t_1,\ldots,t_k)$ for terms $t_i$ and a $k$-ary relation symbol $P$. Formulae are built from atomic formulae by $\varphi_1\wedge\varphi_2$, $\varphi_1\vee\varphi_2$, $\neg\varphi$, $\exists x\,\varphi$ and $\forall x\,\varphi$. The free variables of a formula are defined as usual (a quantifier $\exists x$ or $\forall x$ binds $x$); a *sentence* is a formula without free variables.

**Satisfaction.** For a $\sigma$-structure $\mathfrak A$ and a formula $\varphi(x_1,\ldots,x_n)$ with free variables among $x_1,\ldots,x_n$, and $\vec a\in A^n$, the relation $\mathfrak A\models\varphi(\vec a)$ is defined by induction: a constant has the value $c^{\mathfrak A}$ and a variable $x_i$ the value $a_i$; $t_1=t_2$ holds iff the two terms have the same value; $P(t_1,\ldots,t_k)$ holds iff the tuple of values of the terms is in $P^{\mathfrak A}$; $\neg$, $\wedge$ and $\vee$ are interpreted as usual; $\exists y\,\varphi$ holds iff $\varphi$ holds for some $a'\in A$ in place of $y$, and $\forall y\,\varphi$ iff it holds for all $a'\in A$.

**Boolean queries.** A *Boolean query* on $\sigma$-structures is a subclass $\mathcal C\subseteq\mathrm{STRUCT}[\sigma]$ closed under isomorphism (an isomorphism being a bijection between universes that preserves every relation and every constant, together with its inverse). A Boolean query $\mathcal C$ is *definable in first-order logic* if there is a first-order sentence $\Phi$ of vocabulary $\sigma$ such that $\mathfrak A\in\mathcal C$ iff $\mathfrak A\models\Phi$, for every finite $\sigma$-structure $\mathfrak A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author copy), <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>: Definition 2.1 (vocabularies and structures, pp. 13–14, with the convention that for finite structures vocabularies are finite and relational, possibly with constants, and the notation $\mathrm{STRUCT}[\sigma]$), Definition 2.2 (terms, formulae, free variables and the semantics, pp. 14–15), Definition 2.7 (queries, closure under isomorphism, Boolean queries and definability, p. 17), and Section 6.1 (p. 87), where "in some structures, the order relation is a part of the vocabulary; in others, it is not".
