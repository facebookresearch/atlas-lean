# Encoding a sequence of Post tiles as a ranked tree

Let $P=((u_i,v_i))_{i=1}^n$ be a finite list of tiles of the binary Post correspondence problem: $u_i$ and $v_i$ are words over $\{a,b\}$. Use the ranked alphabet with constant $0$, unary symbols $a,b$ and ternary symbol $h$. For a word $w=c_1\cdots c_m$, write $w(t)=c_1(\cdots c_m(t)\cdots)$, with the empty word acting as the identity.

The tree for the empty sequence of indices is $h(0,0,0)$. If the tree for a sequence is $H=h(x,y,z)$, the tree for that sequence with index $i$ prepended is

$$
h\bigl(u_i(x),\ H,\ v_i(z)\bigr).
$$

Thus the middle child retains the preceding tree, and the two outer branches hold the top and bottom words. Indices may repeat. A PCP solution uses at least one tile and has the same word on its two outer branches; the seed alone is not a solution.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Ranked alphabets and ground terms](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, proof of Theorem 4.2.10, pp. 120–121: the action $w(t)$, Figure 4.2, the seed, and the description of the two new outer subterms.
