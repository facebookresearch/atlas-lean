# The prefix Post correspondence problem

An instance consists of a finite alphabet $B$ and a list of [dominoes](../../post-correspondence-problem/domino.md)
$(u_1,v_1),\ldots,(u_n,v_n)$ over $B$ with [both words nonempty](../../post-correspondence-problem/nonempty-words.md)
in every pair.

The *prefix Post correspondence problem* (prefix PCP) asks whether there are two nonempty index words
$i_1\cdots i_m$ and $j_1\cdots j_k$ over $\{1,\ldots,n\}$ such that one is a prefix of the other and

$$
u_{i_1}\cdots u_{i_m} = v_{j_1}\cdots v_{j_k}.
$$

Indices may repeat, and the two index words may be equal. The prefix condition concerns the indices;
the [top word](../../post-correspondence-problem/top.md) of the first sequence of dominoes must equal the
[bottom word](../../post-correspondence-problem/bottom.md) of the second. The empty list of dominoes has no solution.

## Depends on

- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)
- [Top word of a sequence of dominoes](../../post-correspondence-problem/top.md)
- [Bottom word of a domino sequence](../../post-correspondence-problem/bottom.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape automata*, MFCS 2014, LNCS 8634,
  pp. 352–364. [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), §2.2, p. 3, definition before Lemma 2.3.
