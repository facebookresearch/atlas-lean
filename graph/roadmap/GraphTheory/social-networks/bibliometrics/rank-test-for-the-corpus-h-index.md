# Rank test for the corpus h-index

Let $P$ be a finite target corpus of $n$ works and let $E$ be a finite set of ordered pairs of works, from citing to cited. The count of a work is the number of pairs in $E$ that end at it. List the targets as $p_1,\dots,p_n$ in nonincreasing order of their counts, breaking ties arbitrarily.

**Theorem.** For every rank $i=1,\dots,n$, the [corpus h-index](corpus-h-index.md) of $P$ with respect to $E$ is at least $i$ if and only if $p_i$ has count at least $i$. The empty corpus has index zero.

## Sources

- A. Quesada, *Monotonicity and the Hirsch index*, §2, Definition 2.2, p. 2 of the 2008 author version, for sorted citation vectors and the empty vector. The targets here need not share an author.
