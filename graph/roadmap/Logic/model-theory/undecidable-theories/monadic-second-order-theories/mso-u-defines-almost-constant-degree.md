# MSO+U defines almost constant degree in encoded tree sequences

There is a sentence of [MSO+U](monadic-second-order-logic-with-the-unbounding.md) in the signature
of the order $\le$ and a unary predicate $P_a$ for each letter $a\in\{1,2,3\}$ with the following
meaning. Read on an infinite word $w\in\{1,2,3\}^\omega$, as the structure $(\mathbb N,\le)$ in
which $P_a$ holds at the positions labelled $a$, it holds exactly when $w$
has the letter $1$ at infinitely many positions and its
[tree sequence](tree-sequence-encoded-by-a-word.md), with $n=3$, has these two properties:

1. for every $m$, only finitely many nodes of depth $2$ have fewer than $m$ children;
2. there is a number $c$ such that every node of depth $1$, with finitely many exceptions, has
   exactly $c$ children.

Both properties hold when the tree sequence has only finitely many trees.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)
- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The tree sequence encoded by a word](tree-sequence-encoded-by-a-word.md)

## Proof depends on

- [Comparing dimensions of vector sequences through boundedness](dimension-comparison-through-boundedness.md):
  the comparison of dimensions through boundedness.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the steps of the source's
proof that have no page (p. 21:5): that MSO+U expresses the first property and that the depth-1
nodes have bounded degree; the reformulation of the second property, under the first, through
pairs of alternating infinite sets of depth-1 nodes and the vector sequences that list, for each
node of such a set, the degrees of its children; that MSO+U expresses the reformulated condition
once the linked comparison puts it in terms of boundedness, with sets of depth-3 nodes standing for
vector sequences; and the passage from these conditions on the tree sequence to conditions on the
word.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Lemma 3.1, pp. 21:4–5, and its proof, p. 21:5. See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
