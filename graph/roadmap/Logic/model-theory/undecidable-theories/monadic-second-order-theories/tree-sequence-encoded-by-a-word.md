# The tree sequence encoded by a word

Let $n\ge2$ and let $w\in\{1,\ldots,n\}^\omega$ contain the letter $1$ infinitely often. Its *tree
sequence* $\mathsf{tree}(w)$ is a sequence of finite trees, each with its root at depth $1$ and
its leaves at depth $n$:

- the leaves are the positions of $w$ labelled $n$;
- for $1\le i\le n-1$, two leaves are *$i$-close* when no position strictly between them carries a
  label in $\{1,\ldots,i\}$, and the nodes of depth $i$ are the classes of this equivalence
  relation;
- a node of depth $i+1$ is a child of the unique node of depth $i$ that contains it.

So the roots are the classes of $1$-closeness. Leaves with a letter $1$ between them lie in
different trees, and the trees are listed in the order of their positions. The *degree* of a node
is its number of children.

## Depends on

None among the pages.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

Different words can have the same tree sequence (caption of Figure 1, p. 21:5).

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, §3, p. 21:4, and Figure 1 with its caption, p. 21:5. See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
