# MSO+U compares degrees asymptotically

Monadic second-order logic with the unbounding quantifier can express, of an infinite sequence of finite trees encoded by an ω-word, that almost all nodes of depth one have the same number of children.

For a word $w \in \{1, \ldots, n\}^\omega$ with infinitely many $1$'s, $\mathrm{tree}(w)$ is the infinite sequence of trees of depth $n$ whose leaves are the positions of $w$ labelled $n$, two leaves at positions $x$ and $y$ having a common ancestor at depth $i$ if and only if no position between $x$ and $y$ has a label in $\{1, \ldots, i\}$; in particular a position labelled $1$ separates consecutive trees. The *degree* of a node is its number of children.

**Lemma (Bojańczyk, Parys and Toruńczyk).** There is a formula of [MSO+U](monadic-second-order-logic-with-the-unbounding.md) that defines the set of words $w \in \{1, 2, 3\}^\omega$ with infinitely many $1$'s such that $\mathrm{tree}(w)$ has the following properties:

1. the degree of depth-$2$ nodes tends to infinity;
2. all but finitely many nodes of depth $1$ have the same degree.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)

## Proof depends on

None.

## Expansion

The first condition says that every set of depth-$2$ nodes has unbounded degrees. The second is the hard part: the source expresses it through its results on vector sequences and asymptotic mixes (Lemmas 2.1 and 2.2), saying that for all sets $X, Y$ and functions $g_X$ there is a function $g_Y$ such that $g_X$ is an asymptotic mix of $g_Y$. A good expansion adds pages for Lemmas 2.1 and 2.2 of the source and for this formula.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Lemmas 2.1–2.2 (pp. 21:3–4), Figure 1 (the trees $\mathrm{tree}(w)$) and Lemma 3.1 with its proof (p. 21:4). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
