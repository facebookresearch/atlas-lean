# First-order logic on finite structures

A *vocabulary* $\sigma$ is a set of constant symbols and relation symbols, each relation symbol with an arity; vocabularies of finite structures are finite and have no function symbols. A *$\sigma$-structure* $\mathfrak A$ consists of a universe $A$, an element $c^{\mathfrak A} \in A$ for each constant symbol $c$, and a relation $P^{\mathfrak A} \subseteq A^k$ for each $k$-ary relation symbol $P$ of $\sigma$. It is *finite* if $A$ is finite, and $\mathrm{STRUCT}[\sigma]$ is the class of finite $\sigma$-structures.

The *terms* are the variables and the constant symbols. The *formulas* of first-order logic FO over $\sigma$ are the atomic formulas $t_1 = t_2$ and $P(t_1, \dots, t_k)$, for terms $t_i$ and a $k$-ary relation symbol $P$ of $\sigma$, closed under $\wedge$, $\vee$, $\neg$ and the quantifiers $\exists x$ and $\forall x$. The free variables of an atomic formula are its variables, the connectives keep the free variables of their arguments, and $\exists x\,\varphi$ and $\forall x\,\varphi$ have those of $\varphi$ except $x$. A *sentence* is a formula without free variables. For a formula $\varphi(x_1, \dots, x_n)$ whose free variables are among $x_1, \dots, x_n$, a $\sigma$-structure $\mathfrak A$ and $\vec a \in A^n$, the relation $\mathfrak A \models \varphi(\vec a)$ is defined by induction: the variable $x_i$ takes the value $a_i$ and a constant symbol $c$ the value $c^{\mathfrak A}$; $t_1 = t_2$ holds when $t_1$ and $t_2$ have the same value, and $P(t_1, \dots, t_k)$ when the tuple of their values is in $P^{\mathfrak A}$; $\neg$, $\wedge$ and $\vee$ have their Boolean meaning; and $\exists y\,\varphi$ (respectively $\forall y\,\varphi$) holds when $\varphi$ holds for some (respectively every) value of $y$ in $A$.

An *isomorphism* from $\mathfrak A$ to $\mathfrak B$ is a bijection $h : A \to B$ with $h(c^{\mathfrak A}) = c^{\mathfrak B}$ for each constant symbol $c$ and such that, for each $k$-ary relation symbol $P$, a tuple $(a_1, \dots, a_k)$ is in $P^{\mathfrak A}$ if and only if $(h(a_1), \dots, h(a_k))$ is in $P^{\mathfrak B}$.

For $m \ge 0$, an *$m$-ary query* on $\sigma$-structures is a mapping $Q$ that associates with each structure $\mathfrak A$ a set $Q(\mathfrak A) \subseteq A^m$ and is closed under isomorphism: if $h$ is an isomorphism from $\mathfrak A$ to $\mathfrak B$, then $Q(\mathfrak B) = h(Q(\mathfrak A))$. It is *definable* in FO if some formula $\varphi(x_1, \dots, x_m)$ satisfies $Q(\mathfrak A) = \{\vec a \in A^m \mid \mathfrak A \models \varphi(\vec a)\}$ for every $\mathfrak A$. A $0$-ary query is *Boolean*: it takes the value true or false, and it is identified with the class of finite structures on which it is true, a subclass of $\mathrm{STRUCT}[\sigma]$ closed under isomorphism. It is definable in FO if some sentence $\Phi$ satisfies $Q(\mathfrak A) = \text{true}$ exactly when $\mathfrak A \models \Phi$; the Boolean query *defined* by a sentence $\Phi$ is the class of finite structures satisfying it.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Section 2.1, Definitions 2.1 and 2.2, the conventions on vocabularies for finite structures and the semantics of first-order formulas, pp. 13–15; homomorphisms and isomorphisms, pp. 16–17; Definition 2.7, p. 17.
