# Earley-type recognition of tree-adjoining languages in O(n⁶) time

Tree-adjoining grammars generate some languages that no context-free grammar generates, yet membership is still decidable in polynomial time. For each fixed tree-adjoining grammar, a chart recognizer uses four input positions per item and takes $O(n^6)$ time on an input of length $n$.

**Theorem.** Let $G = (\Sigma, NT, I, A, S)$ be a tree-adjoining grammar with adjoining constraints, and let $n$ be the length of the input word.

1. *(Fixed grammar.)* For a fixed adjunction-only grammar, membership in $L(G)$ is decidable in time $O(n^6)$ by a CKY-type recognizer. It fills a four-dimensional table whose entry $(i, j, k, l)$, for positions $0 \le i \le j \le k \le l \le n$, holds the nodes of derived trees that span the input from $i$ to $l$ with the foot covering the gap from $j$ to $k$. The recognizer assumes that every node of an elementary tree has at most two children, which loses no generality: every tree-adjoining grammar has an equivalent one with this property.
2. *(Earley-type recognizer, with grammar size.)* For the displayed grammar-size factors, assume $n\ge 1$ and that the set $A$ of auxiliary trees is nonempty. Let $N$ be the maximum number of nodes in an elementary tree. There is an Earley-type recognizer that decides membership in worst-case time

    $$O\big(|A| \cdot |A \cup I| \cdot N \cdot n^{6}\big)$$

    and space $O\big(|A \cup I| \cdot N \cdot n^{4}\big)$. Predicting and completing substitution at marked frontier nodes does not increase these worst-case bounds. Adding pointers to the items turns it into a parser.

In the Earley-type recognizer the $n^6$ factor comes from the adjoining step. Its items record, for a dotted node, the input positions to the left and to the right of the foot, and combining an auxiliary-tree item with an item for the node where it adjoins ranges over six input positions. The grammar factor $|A| \cdot |A \cup I| \cdot N$ bounds the number of pairs of dotted trees that this step combines. The first published implementation of an Earley-type recognizer for tree-adjoining grammars had worst-case time $O(|G|^2 n^9)$ and space $O(|G| n^6)$, where $|G|$ is the size of the grammar; the bounds in item 2 are those of the algorithm in its later handbook form.

## Depends on

- [Tree-adjoining grammar](tree-adjoining-grammar.md)

## Proof depends on

- [Tree-adjoining grammar](tree-adjoining-grammar.md)

## Expansion

**Item 1 (CKY-type table).** Vijay-Shanker and Joshi (§3.3, steps 6–9) visit $(i,j,k,l)$ in four nested loops: $l$ from $0$ up to $n$, $i$ from $l$ down to $0$, $j$ from $i$ up to $l$, and $k$ from $l$ down to $j$. In the adjoining case, $A[m,j,k,p]$ is earlier because $p<l$ or $m>i$. The other entry, $A[i,m,p,l]$, has the same outer boundaries as $A[i,j,k,l]$; it is earlier because $m<j$ or $p>k$. Thus the directions of the two inner loops matter. Check the remaining cases in §3.5 in the same order. Each of the $O(n^4)$ entries takes at most two further loops over input positions, giving $O(n^6)$ time for a fixed grammar.

**Item 2 (handbook chart).** A dotted elementary-tree node, four input positions and the adjunction flag give the $O(|A \cup I|\cdot N\cdot n^4)$ space bound. Adjoining combines items involving up to six input positions, giving the stated time bound. Joshi and Schabes (§10.1, Fig. 10.6) give a necessary property of a chart item: the recognized part of the tree spans the recorded substring, and the inner indices delimit the foot span when the recognized part contains the foot. To complete the proof, show that the chart rules preserve this property and that every successful derivation produces an accepting item. The 1988 recognizer uses different states: its Invariant 1 (§3.2) includes a valid-prefix condition that the handbook recognizer does not maintain (§10.8). The two inductions sketched in the 1988 paper (§3.7), on the number of states added and on a state rank, concern that earlier recognizer; they do not establish completeness for the handbook chart.

## Sources

- K. Vijay-Shanker and A. K. Joshi, "Some computational properties of tree adjoining grammars", in *Proceedings of the 23rd Annual Meeting of the Association for Computational Linguistics (ACL 1985)*, 1985, 82–93, [doi:10.3115/981210.981221](https://doi.org/10.3115/981210.981221), [ACL Anthology P85-1011](https://aclanthology.org/P85-1011/). Section 2, p. 84 (O(n⁶) parsing); Section 3.3 (the CKY-type algorithm, the four-dimensional array and the at-most-two-children assumption), pp. 86–88; Section 3.4 (complexity O(n⁶)) and Section 3.5 (correctness), p. 88.
- A. K. Joshi and Y. Schabes, "Tree-adjoining grammars", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, Vol. 3: *Beyond Words*, Springer, 1997, 69–123, [doi:10.1007/978-3-642-59126-6_2](https://doi.org/10.1007/978-3-642-59126-6_2); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=4856f0b70e93ec66273fb812c57e0ac08d41b000&repid=rep1&type=pdf). Section 10 (Earley-type parser for TAGs): Section 10.1 and Figure 10.6 (the span property of chart items), Section 10.2 (the algorithm), Section 10.5 (time and space bounds), Section 10.6 (the parser), Section 10.7 (substitution), and Section 10.8 (the valid-prefix property and its cost).
- Y. Schabes and A. K. Joshi, "An Earley-type parsing algorithm for tree adjoining grammars", in *Proceedings of the 26th Annual Meeting of the Association for Computational Linguistics (ACL 1988)*, 1988, 258–269, [doi:10.3115/982023.982055](https://doi.org/10.3115/982023.982055), [ACL Anthology P88-1032](https://aclanthology.org/P88-1032/). Section 1 (comparison with the O(n⁶) CKY-type algorithm), p. 259; Section 3.2 (Invariant 1 for the 1988 recognizer’s states), p. 261; Section 3.7 (sketch of the two inductions for that invariant), p. 265; Section 3.8 (implementation with worst-case time O(|G|²n⁹) and space O(|G|n⁶)), p. 265.
