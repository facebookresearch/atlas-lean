# Vector sequences and asymptotic mixes

A *number sequence* is an element of $\mathbb N^\omega$, an infinite sequence of natural numbers.
A *vector sequence* is an element of $(\mathbb N^*)^\omega$: at each position $i$ it carries a
finite tuple of natural numbers, and the lengths of these tuples may vary with $i$. A number
sequence $f$ is a *member* of a vector sequence $\mathbf f$, written $f\in\mathbf f$, when for
each position $i$ the value $f(i)$ occurs as an entry of the $i$-th tuple of $\mathbf f$.

Number sequences $f$ and $g$ are *asymptotically equivalent* when, for every set
$S\subseteq\mathbb N$ of positions, $f$ is bounded on $S$ exactly if $g$ is. A vector sequence $\mathbf f$ is an *asymptotic mix* of $\mathbf g$ when each member of
$\mathbf f$ is asymptotically equivalent to at least one member of $\mathbf g$.

The *dimension* of a tuple is its length. A vector sequence has dimension $d$ when every one of its
tuples has length $d$, and *bounded dimension* when the lengths of its tuples are bounded. It
*tends to infinity* when, for each $m$, only finitely many of its tuples have an entry below $m$.
Finally, $\mathbf f\le\mathbf g$ means that at each position the two tuples have equal length and
each entry of the tuple of $\mathbf f$ is at most the corresponding entry of the tuple of
$\mathbf g$.

## Depends on

None among the pages.

## Proof depends on

None.

## Sources

- M. Bojańczyk, P. Parys and S. Toruńczyk, [*The MSO+U Theory of (N, <) Is Undecidable*](https://doi.org/10.4230/LIPIcs.STACS.2016.21), *STACS 2016*, article 21, §2, pp. 21:2–4. See also the [arXiv version](https://arxiv.org/abs/1502.04578v2).
