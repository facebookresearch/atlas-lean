# Comparing dimensions of vector sequences through boundedness

Let $\mathbf f_1$ and $\mathbf f_2$ be [vector sequences](vector-sequences-and-asymptotic-mixes.md)
of bounded dimension that tend to infinity and have no empty tuple. Then the two conditions below
are equivalent:

1. at infinitely many positions the tuple of $\mathbf f_1$ is longer than the tuple of
   $\mathbf f_2$;
2. some $\mathbf g_1\le\mathbf f_1$ fails, for every $\mathbf g_2\le\mathbf f_2$, to be an asymptotic
   mix of $\mathbf g_2$.

## Depends on

- [Vector sequences and asymptotic mixes](vector-sequences-and-asymptotic-mixes.md)

## Proof depends on

- [Some $d$-dimensional vector sequence is no asymptotic mix of a $(d-1)$-dimensional one](vector-sequence-not-a-mix-of-lower-dimension.md):
  a sequence of the larger dimension that is no asymptotic mix of one of smaller dimension.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the steps that have no
page: for a vector sequence $\mathbf f$ of dimension $d$ that tends to infinity, every vector
sequence of dimension $d$ is coordinatewise asymptotically equivalent to some
$\mathbf g\le\mathbf f$; vector sequences of bounded dimension that are coordinatewise
asymptotically equivalent are asymptotic mixes of each other; and, when $\mathbf f$ has bounded
dimension, tends to infinity and has no empty tuple, every vector sequence with no empty tuple
whose tuples are, at almost every position, no longer than those of $\mathbf f$ is an asymptotic
mix of a suitable $\mathbf g\le\mathbf f$; the asymptotic mix relation is transitive, and changing
a number sequence at finitely many positions keeps it asymptotically equivalent; a vector sequence
of dimension $d$ that is an asymptotic mix of no vector sequence of dimension $d-1$ is an asymptotic
mix of no vector sequence of any smaller positive dimension; for a vector sequence with no
empty tuple, a member on an infinite set of positions extends to a member on all positions; and
reindexing along the increasing enumeration of an infinite set of positions carries the linked
notions over to sequences indexed by that set.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, Lemma 2.2 and its proof, p. 21:4. See also the [arXiv version](https://arxiv.org/abs/1502.04578v2). Bojańczyk, Parys and Toruńczyk supply the lemma without the hypothesis that no tuple is empty, and the strategy of its proof (Lemma 2.2, p. 21:4); the lemma with the added hypothesis, and its proof, are derived here.
