# MSO+U encodes accepting runs of two-counter machines

A *two-counter machine* here has finitely many states, among them a designated initial and a
designated final state, and two counters with values in $\mathbb N$. Its transitions may be
nondeterministic; each one increments a counter, decrements a counter, or tests a counter for
zero; a decrement applies only to a positive counter, and a zero test only to a counter equal to
$0$. An *accepting run* is a finite run that starts in the initial state with both counters $0$
and ends in the final state. A vector $(m_1,\ldots,m_{2\ell})$ *describes* a run with $\ell$
configurations when, for each $i\le\ell$, the numbers $m_{2i-1}$ and $m_{2i}$ are the values of the
first and the second counter in the $i$-th configuration; the states are not recorded.

For every such machine one can compute a sentence of
[MSO+U](monadic-second-order-logic-with-the-unbounding.md) in the signature of the order $\le$ and
a unary predicate $P_a$ for each letter $a\in\{1,2,3,4\}$. Read on an infinite word
$w\in\{1,2,3,4\}^\omega$, as the structure $(\mathbb N,\le)$ in which $P_a$ holds at the
positions labelled $a$, it holds exactly when $w$ has the letter $1$ at infinitely many
positions, its [tree sequence](tree-sequence-encoded-by-a-word.md), with $n=4$, has infinitely many trees, and
that tree sequence, with the children of each node ordered by position, has four properties:

1. for every $m$, only finitely many nodes of depth $3$ have fewer than $m$ children;
2. there is a number $d$ such that every node of depth $1$, with finitely many exceptions, has
   exactly $d$ children;
3. for each $i\in\{1,\ldots,d\}$ there is a number $n_i$ such that every node of depth $2$ that
   is the $i$-th child of its parent, with finitely many exceptions, has exactly $n_i$ children;
4. the vector $(n_1-1,\ldots,n_d-1)$ describes an accepting run of the machine.

Each counter value is shifted by one because every depth-2 node has at least one child.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)
- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The tree sequence encoded by a word](tree-sequence-encoded-by-a-word.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md):
  computing the sentence means that a multi-stack Turing machine maps an encoding of each
  machine to an encoding of its sentence.

## Proof depends on

- [MSO+U defines almost constant degree in encoded tree sequences](mso-u-defines-almost-constant-degree.md):
  almost constant degree of the depth-1 nodes.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the steps of the proof
that have no page: that MSO+U expresses the first property; the flattening of a tree sequence,
through which the linked lemma expresses the second property; depth-2 selectors, the corrected test
that defines them, and the third property; selectors that represent zero, the corrected test for a
selector that increments another, and the fourth property; the passage from these conditions on the
tree sequence to conditions on the word; and that having infinitely many trees is expressible.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21: the machine convention, p. 21:5; runs described by vectors, Lemma 3.2 and Figure 2, p. 21:6; the proof of Lemma 3.2, pp. 21:6–7. See also the [arXiv version](https://arxiv.org/abs/1502.04578v2). Bojańczyk, Parys and Toruńczyk supply Lemma 3.2 and the construction of its proof (pp. 21:6–7); the corrected selector and incrementation tests are derived here.
