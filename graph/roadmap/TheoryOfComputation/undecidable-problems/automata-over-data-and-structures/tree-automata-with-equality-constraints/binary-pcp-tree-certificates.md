# Tree certificates for binary Post correspondence

Let $P$ be a finite list of [dominoes](../../post-correspondence-problem/domino.md) $(u_i,v_i)$ over $\{a,b\}$. The ranked alphabet has a constant $0$, unary symbols $a,b$ and a ternary symbol $h$. For a word $w=c_1\cdots c_k$, write $w(x)=c_1(\cdots c_k(x)\cdots)$, with $\varepsilon(x)=x$ for the empty word.

A chain for $P$ is a ground term of one of the following forms:

- $h(0,0,0)$;
- $t=h(u_i(x),s,v_i(z))$, where $i$ is an index of $P$ and $s=h(x,y,z)$ is a chain for $P$. The same index may occur at several nodes.

For a path $p$ of child indices, numbered from $1$ at each node, let $t|_p$ be the subterm at $p$. Juxtaposition concatenates paths, $1^m$ denotes $m$ first-child steps and $|w|$ is the length of $w$. The two equality tests at a node of the second form are

$$
t|_{1\,1^{|u_i|}}=t|_{21},\qquad t|_{3\,1^{|v_i|}}=t|_{23}.
$$

A *certificate* is a chain of the second form whose root also satisfies $t|_1=t|_3$. The base term alone is not a certificate.

## Depends on

- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Ranked alphabets and ground terms](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 18 November 2008 edition, HAL hal-03367725v1, Chapter 4, §4.2.1, pp. 114–115 (position tests), and §4.2.3, proof of Theorem 4.2.10, pp. 120–121, including Figure 4.2 (term format and equality guards); read 23 December 2026.
