# The traversal resynchronizer

Fix an integer $k\ge 0$. The regular resynchronizer $R_k$ has $2k$ input parameters: sets of positions
$A_i$ for moves to the right and $B_i$ for moves to the left, with $0\le i<k$. The sets need not be disjoint.
On a nonempty input word its formula permits a move from $x$ to $y$ in exactly the following cases:

- $x=y$;
- $x<y$ and for some $i$, $x\in A_i$ and no position $z$ with $x<z<y$ belongs to $A_i$;
- $y<x$ and for some $i$, $x\in B_i$ and no position $z$ with $y<z<x$ belongs to $B_i$.

The target $y$ may carry the same label as $x$. One choice of the sets must work for all output positions of
the pair of origin graphs. For $k=0$ there are no sets and only the equality case applies.

## Remarks

The source's claims beyond the statement above. Kuperberg and Martens describe the label constraint in terms of
not traversing another position with the same directional label (§4.2, p. 58:8). Their full version makes a
label available again at the last target of the previous rightward moves with that label (Appendix A.5, p. 51:19).
The definition here follows that convention. The displayed rightward test in §4.2, p. 58:8, instead includes
$y$ in the interval $[x+1,y]$ tested for absence of the label.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Monadic second-order logic over words](../../../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [Traversal of input positions by old origins](origin-traversal.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, notation on p. 58:2 and §4.2, Definition 13 and construction before Lemma 14, p. 58:8.
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), Appendix A.5, pp. 51:18–51:19, in particular the rule for freeing an index.
