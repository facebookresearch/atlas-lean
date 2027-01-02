# A vector sequence has unbounded dimension exactly when one of two kinds of sub-extraction does

A sequence of tuples of natural numbers contains arbitrarily long tuples exactly when, after dropping some tuples and some entries, either a sequence tending to infinity or a bounded sequence of runs of consecutive entries remains that still contains arbitrarily long tuples.

A vector sequence is a sequence $f=(v_0,v_1,v_2,\ldots)$ of finite tuples of natural numbers, where empty tuples are allowed. Its dimension $\dim(f)$ is the sequence of the numbers of entries of $v_0,v_1,v_2,\ldots$, and $\dim(f)$ is unbounded when for every $k\in\mathbb N$ some $v_i$ has at least $k$ entries. The sequence $f$ tends to infinity when every natural number is an entry of only finitely many of the $v_i$, and it is bounded when some $n\in\mathbb N$ is larger than all its entries.

A sub-sequence of $f$ keeps infinitely many of the $v_i$, in their order. An extraction of $f$ deletes some of the entries of some of the $v_i$ but keeps at least one entry of each $v_i$, so a vector sequence with an empty tuple has no extraction; the extraction is interval-closed when the entries it keeps in each $v_i$ form a block of consecutive entries of $v_i$. A sub-extraction of $f$ is obtained by first passing to a sub-sequence of $f$ and then taking an extraction of that sub-sequence.

For every vector sequence $f$, $\dim(f)$ is unbounded exactly when at least one of the following holds:

1. some sub-extraction $g$ of $f$ tends to infinity and $\dim(g)$ is unbounded;
2. some interval-closed sub-extraction $g$ of $f$ is bounded and $\dim(g)$ is unbounded.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): vector sequences, their dimension and tending to infinity, p. 12:6; sub-sequences, extractions, interval-closed extractions and sub-extractions, Section 3.1, p. 12:7; Lemma 3.2 with its proof, p. 12:8, where bounded vector sequences are defined.
