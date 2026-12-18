# The ordered-chain axiom

In the binary signature of $\mathcal C_{\mathrm{ord}}$, write $x<y$ for $x\le y$ and $x\ne y$. Define the repaired ordered-chain axiom $A_{\mathrm{ord}}$ as the conjunction of the following first-order clauses. Variables in each clause range over the universe and are universally quantified unless introduced as witnesses.

1. The relation $\le$ is reflexive, antisymmetric, and transitive.
2. Each $x$ has a strictly comparable element $y$: either $x<y$ or $y<x$.
3. There are no $S$-loops, and each element has at most one $S$-predecessor and at most one $S$-successor.
4. If $S(x,y)$, then $y\not\le x$.
5. If $x<y$, some $z$ satisfies $S(x,z)$ and $x\le z\le y$.
6. If $E(x,y)$, there are $u,v$ with $x\le u$, $S(u,v)$, $u\not\le v$, and $v\le y$.
7. If $S(x,y)$, $x\le y$, and $E(x,z)$, then $E(y,z)$.
8. If $S(y,z)$, $y\le z$, and $E(x,z)$, then $E(x,y)$.
9. If $S(x,y)$, $x\le y$, and some $w$ satisfies $E(x,w)$, then some $z$ satisfies $E(y,z)$ but not $E(x,z)$.
10. If $S(x,y)$ and $x\le y$, and some element has an $E$-edge to $x$, then some $z$ satisfies $E(z,x)$ but not $E(z,y)$.
11. If $E(x,y)$, some $z$ satisfies $S(y,z)$ and $y\le z$.
12. If $x\le u$, $S(u,y)$, and $u\not\le y$, then $E(x,y)$.
13. If $S(x,y)$, $x\le y$, $S(y,z)$, and $y\le z$, and some $u$ satisfies $E(u,x)$, then some $v$ satisfies $E(v,y)$.

Clause 9 supplies the outgoing-edge guard missing from the printed clause (ix) and replaces its mistyped $\neg E(x,y)$ with $\neg E(x,z)$, in the notation above. Clause 13 is an additional clause, not one of the printed axioms. It prevents a block with incoming $E$-edges from having two or more consecutive elements without incoming $E$-edges after its last element with one.

## Depends on

- [Finite disjoint unions of ordered chains](ordered-chain-class.md)

## Proof depends on

None.

## Sources

- Aliaume Lopez, "When locality meets preservation", Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, doi:10.1145/3531130.3532498, arXiv:2204.02108v1, Section 5.1, axioms (i)–(xii), p. 20 (clause (ix) is repaired here), and Lemma 5.6(e), p. 23 (successor-block size step addressed by the added clause).
