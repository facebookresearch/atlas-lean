# The three-variable fragment of many-sorted first-order logic

Fix a relational vocabulary $(\mathit{Pred}, \mathit{ar})$, in which each predicate symbol $P$ has an arity $\mathit{ar}(P) \in \mathbb{N}$, and three distinct variables $x$, $y$, $z$; write $W = \{x, y, z\}$. The *three-variable formulas* over $(\mathit{Pred}, \mathit{ar})$ are given by

$$
\varphi ::= P\mathbf{u} \mid \neg\varphi \mid \varphi \wedge \varphi \mid \exists u\,\varphi
$$

where $P \in \mathit{Pred}$, $\mathbf{u} = (u_1, \dots, u_n)$ is a string of variables from $W$ of length $n = \mathit{ar}(P)$, and $u \in W$. There is no equality symbol, and there are no constants or function symbols.

A *standard model* $\mathfrak{S} = (O, I, O_x, O_y, O_z)$ consists of a set $O$ of objects, an interpretation $I$ that sends each $P \in \mathit{Pred}$ to a set $I(P) \subseteq O^{\mathit{ar}(P)}$, and nonempty sets $O_x, O_y, O_z \subseteq O$, the ranges of the three variables. An *assignment* is a map $g$ on $W$ with $g(u) \in O_u$ for each $u \in W$. Truth of a three-variable formula at an assignment $g$ in $\mathfrak{S}$ is defined by recursion: $P(u_1, \dots, u_n)$ is true if and only if $(g(u_1), \dots, g(u_n)) \in I(P)$; negation and conjunction have their Boolean meaning; and $\exists u\,\varphi$ is true if and only if $\varphi$ is true at $g[u \mapsto d]$ for some $d \in O_u$, where $g[u \mapsto d]$ agrees with $g$ except that it sends $u$ to $d$. A three-variable formula is *satisfiable* if it is true at some assignment in some standard model.

## Remarks

The source calls certain dependence models "standard models for the three-variable fragment of many-sorted first-order logic" (p. 976): those in which "the admissible assignments $A$ include all functions from $x, y, z$ to the Cartesian product $Val(x) \times Val(y) \times Val(z)$, where $Val(x) := \{s(x) : s \in A\}$ and similarly for $Val(y), Val(z)$" (p. 975), a structure that "is not a full dependence model in our sense, since each variable can have its own range of objects." (p. 976). It adds that "CRS quantifiers just are the first-order quantifiers on standard models." (p. 976). The source does not spell out the syntax or the semantics of the fragment; the page adds them, with each of $x$, $y$, $z$ ranging over its own nonempty subset of the domain and the predicate symbols interpreted on the whole domain, as in those dependence models.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 5.3, pp. 975–976 (Fact 5.15 and the proof of Fact 5.16), and Section 6.3, p. 982 (the proof of Theorem 6.10).
