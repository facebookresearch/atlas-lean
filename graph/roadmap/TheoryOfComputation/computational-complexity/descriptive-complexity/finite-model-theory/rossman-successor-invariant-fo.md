# Rossman: successor-invariant FO is more expressive than FO

Successor-invariant first-order logic, whose sentences may use a successor relation but must not depend on which successor is chosen, defines properties of finite structures that are not first-order definable without it.

**Theorem (Rossman, 2007).** A first-order sentence $\varphi$ over $\sigma \cup \{S\}$, with $S$ a fresh binary symbol, is successor-invariant if for every finite $\sigma$-structure $\mathfrak A$ and any two successor relations $S_1, S_2$ on $A$ (each the graph of the successor function of a linear order on $A$), $(\mathfrak A, S_1) \models \varphi \iff (\mathfrak A, S_2) \models \varphi$; it then defines the class of finite $\sigma$-structures $\mathfrak A$ with $(\mathfrak A, S) \models \varphi$ for some (equivalently all) successor $S$. There is a finite relational vocabulary $\sigma$ and a successor-invariant first-order sentence over $\sigma \cup \{S\}$ that defines a class of finite $\sigma$-structures not definable by any first-order $\sigma$-sentence. Hence successor-invariant first-order logic is strictly more expressive than first-order logic on finite structures.

## Expansion

The separating property is the parity of a distinguished set $A$ in structures that contain, in an encoded form, the powerset of $A$. With a successor relation on $A$ one can express that $A$ has an even number of elements, by a set in the powerset that contains every second element of $A$. The other parts of the structures are chosen so that a first-order formula derives a successor relation on $A$ from any successor relation on the whole structure; hence the property is definable by a successor-invariant sentence. The main work is to show that without a successor no first-order sentence defines it. For every $r$, Rossman obtains by a probabilistic construction two such structures, one with the property and one without it, on which Duplicator wins the $r$-round Ehrenfeucht–Fraïssé game.

Key unstated prerequisites needed before this node is ready for formalization:

- Order-invariant and successor-invariant definability over finite structures
- The probabilistic construction of structures that agree on all first-order sentences of a given quantifier rank, although only one of them has the property

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- B. Rossman, "Successor-invariant first-order logic on finite structures", Journal of Symbolic Logic 72(2) (2007), 601–618, [doi:10.2178/jsl/1185803625](https://doi.org/10.2178/jsl/1185803625) (Section 2 for the class of structures, Theorem 3.8 for successor-invariant definability, Section 4 for undefinability).
