# The tile axioms enforce unique labels and local matching

Let $S$ be the finite tile set of a bordered domino system, and let $H,V\subseteq S\times S$ be its horizontal and vertical matching relations. Use the horizontal and vertical role names $r_x,r_y$ from the geometric encoding and choose a distinct concept name $A_a$ for each $a\in S$, none of them a border name. Suppose an ALCQIO interpretation satisfies the inclusions

$$
\top\sqsubseteq\bigvee_{a\in S}\left(A_a\sqcap\bigwedge_{b\in S\setminus\{a\}}\neg A_b\right),
\qquad
A_a\sqsubseteq
\left(\bigvee_{b:(a,b)\in H}\forall r_x.A_b\right)\sqcap
\left(\bigvee_{b:(a,b)\in V}\forall r_y.A_b\right)\quad(a\in S),
$$

where an empty disjunction denotes $\bot$ and an empty conjunction denotes $\top$. Then each domain element $u$ belongs to exactly one tile concept, with tile denoted by $\tau(u)$. For every $r_x$-edge from $u$ to $v$, $(\tau(u),\tau(v))\in H$; for every $r_y$-edge from $u$ to $v$, $(\tau(u),\tau(v))\in V$.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO interpretations](alcqio-interpretations.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Geometric axioms for the domino encoding](tiling-grid-geometry-axioms.md)
- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, Proceedings of IJCAI 2007, pp. 453–458, https://ijcai.org/proceedings/2007/0071.pdf, §4, p. 458, tile labelling and matching clause of the first TBox.
