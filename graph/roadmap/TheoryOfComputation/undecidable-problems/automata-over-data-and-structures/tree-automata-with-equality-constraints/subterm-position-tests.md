# Equality and disequality tests at positions in a term

Let $t$ be a finite ground term over a finite ranked alphabet $F$ with at least one constant, and let $k$ be the greatest arity in $F$. An address is a finite word over $\{1,\ldots,k\}$: the empty word denotes the root, and appending $i$ selects the $i$-th child, counting from one. Write $\operatorname{Pos}(t)$ for the addresses that exist in $t$, and $t|_p$ for the whole subterm rooted at such an address $p$.

An equality test $p=p'$ is true on $t$ exactly when both addresses belong to $\operatorname{Pos}(t)$ and $t|_p$ and $t|_{p'}$ are identical as labeled, ordered trees. The disequality test $p\ne p'$ is its Boolean negation: it is true if either address is absent, even if both are absent. A guard is a Boolean combination of these tests, with the empty conjunction true and the empty disjunction false.

## Example

If $f$ is binary and $a$ is a constant, then $f(a,f(a,b))$ satisfies $1=21$ (with $b$ another constant): child $1$ and child $1$ of child $2$ both carry the term $a$.

## Depends on

- [Ranked alphabets and ground terms](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, preliminaries, pp. 15–16 (terms and positions), and §4.2.1, p. 114 (satisfaction of constraints and Example 4.2.1).
