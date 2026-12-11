# First-order transductions by atomic operations

In the convention of Gajarský and coauthors, a first-order transduction takes a structure as input and can have several possible outputs. Its signature is finite: relation symbols have finite arities and function symbols denote unary partial functions. An atomic formula with an undefined term is false.

A transduction is an atomic operation from the following list, or a finite composition of such operations. Each formula is evaluated in the structure to which its operation is applied.

1. **Relation extension:** given $\varphi(x_1,\ldots,x_k)$, add a new $k$-ary relation containing exactly the tuples satisfying $\varphi$.
2. **Restriction:** keep exactly the elements satisfying a unary formula and take the induced substructure. A retained element's function value becomes undefined if it lies outside the retained set.
3. **Reduct:** forget a specified relation symbol.
4. **Copying:** take the disjoint union of two copies of the input and add a unary function sending both copies of each element to its representative in the original copy.
5. **Function extension:** given $\varphi(x,y)$, add a unary partial function whose value at $x$ is the unique $y$ satisfying $\varphi(x,y)$. It is undefined when there is no such $y$ or more than one.
6. **Unary lift:** fix a rule $\sigma$ assigning each input $A$ a nonempty family of subsets of its domain. Choose any $U\in\sigma(A)$ and add a unary predicate interpreted by $U$.

The composite $I;J$ in the source's notation first applies $J$, then $I$ to a possible output of $J$. A transduction using no unary lifts is called *deterministic* and has exactly one output for each input.

## Remarks

Copying here creates new elements. In the [graph-class convention](first-order-graph-transductions.md), the interpretation keeps the original vertex set, and the final induced subgraph can only discard vertices. The two definitions should not be identified merely because they share a name.

## Depends on

## Proof depends on

## Sources

- J. Gajarský, S. Kreutzer, J. Nešetřil, P. Ossona de Mendez, M. Pilipczuk, S. Siebertz and S. Toruńczyk, [“First-Order Interpretations of Bounded Expansion Classes”](https://doi.org/10.4230/LIPIcs.ICALP.2018.126), ICALP 2018, LIPIcs 107, §2, pp. 126:5–126:6, “Structures,” “Transductions” and Definition 2.1 ([published paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/LIPIcs.ICALP.2018.126/LIPIcs.ICALP.2018.126.pdf)).
- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023; [full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §8.1, for the graph-class convention.
