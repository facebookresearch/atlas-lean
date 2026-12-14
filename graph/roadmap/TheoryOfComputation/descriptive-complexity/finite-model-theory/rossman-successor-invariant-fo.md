# Rossman: successor-invariant FO is more expressive than FO

Successor-invariant first-order logic, whose sentences may use a successor relation but must not depend on which successor is chosen, defines properties of finite structures that are not first-order definable without it.

**Theorem (Rossman, 2007).** A first-order sentence $\varphi$ over $\sigma \cup \{S\}$, with $S$ a fresh binary symbol, is successor-invariant if for every finite $\sigma$-structure $\mathfrak A$ and any two successor relations $S_1, S_2$ on $A$ (each the graph of the successor function of a linear order on $A$), $(\mathfrak A, S_1) \models \varphi \iff (\mathfrak A, S_2) \models \varphi$; it then defines the class of finite $\sigma$-structures $\mathfrak A$ with $(\mathfrak A, S) \models \varphi$ for some (equivalently all) successor $S$. There is a finite relational vocabulary $\sigma$ and a successor-invariant first-order sentence over $\sigma \cup \{S\}$ that defines a class of finite $\sigma$-structures not definable by any first-order $\sigma$-sentence. Hence successor-invariant first-order logic is strictly more expressive than first-order logic on finite structures.

## Expansion

The separating property is built from a structure combining a Boolean-algebra-like part, where any successor relation allows defining parity of a set by chaining, with a part that makes this parity invariant of the choice of successor. Rossman shows that without a successor no first-order sentence defines the property, using a Hanf-locality argument on finite structures whose local neighbourhoods are isomorphic but whose parity differs, while with any successor the property is definable in a uniform way.

Key unstated prerequisites needed before this node is ready for formalization:

- Order-invariant and successor-invariant definability over finite structures
- Hanf locality and its use to bound the expressive power of first-order logic

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- B. Rossman, "Successor-invariant first-order logic on finite structures", Journal of Symbolic Logic 72(2) (2007), 601–618, [doi:10.2178/jsl/1185803625](https://doi.org/10.2178/jsl/1185803625) (main theorem).
