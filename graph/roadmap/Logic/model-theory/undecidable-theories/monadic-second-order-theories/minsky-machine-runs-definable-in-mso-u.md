# Minsky machine runs are definable in MSO+U on infinite words

For every Minsky machine one can compute an MSO+U formula on infinite words that is satisfiable exactly when the machine has a finite accepting run.

For a word $w \in \{1, \ldots, n\}^\omega$ with infinitely many $1$'s, $\mathrm{tree}(w)$ is the infinite sequence of trees of depth $n$ whose leaves are the positions of $w$ labelled $n$, two leaves at positions $x$ and $y$ having a common ancestor at depth $i$ if and only if no position between $x$ and $y$ has a label in $\{1, \ldots, i\}$; in particular a position labelled $1$ separates consecutive trees. The *degree* of a node is its number of children.

**Lemma (Bojańczyk, Parys and Toruńczyk).** For every two-counter Minsky machine with designated initial and final states one can compute a formula of [MSO+U](monadic-second-order-logic-with-the-unbounding.md) that defines the set of words $w \in \{1, 2, 3, 4\}^\omega$ with infinitely many $1$'s such that $\mathrm{tree}(w)$ has the following properties:

1. the degree of depth-$3$ nodes tends to infinity;
2. all but finitely many depth-$1$ nodes have the same degree $d$;
3. for every $i \in \{1, \ldots, d\}$, all but finitely many depth-$2$ nodes that are an $i$-th child have the same degree $n_i$;
4. $n_1 - 1, \ldots, n_d - 1$ describe an accepting run of the machine from the initial state with both counters zero.

In particular the formula is satisfiable if and only if the machine has a finite accepting run.

## Depends on

- [Monadic second-order logic with the unbounding quantifier](monadic-second-order-logic-with-the-unbounding.md)

## Proof depends on

- [MSO+U compares degrees asymptotically](mso-u-compares-degrees-asymptotically.md)

## Proof sketch

Lemma 3.2 effectively produces a formula defining a language over $\{1,2,3,4\}$. Its words have infinitely many occurrences of $1$. In the tree sequence encoded by such a word the depth-3 degrees tend to infinity, and all but finitely many depth-1 nodes have a common degree $d$. For each $1\le i\le d$, all but finitely many depth-2 nodes that are $i$th children have a common degree $n_i$. Consecutive pairs in $n_1-1,\ldots,n_d-1$ encode the two counters in successive configurations of an accepting run. Subtracting one matters: a depth-2 node cannot have degree zero. Lemmas 2.1–2.2 and 3.1 let the logic compare the relevant degrees through boundedness, without adding arithmetic to the signature.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, the machine convention (p. 21:5), and Lemma 3.2 with its proof (pp. 21:6–7). See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
