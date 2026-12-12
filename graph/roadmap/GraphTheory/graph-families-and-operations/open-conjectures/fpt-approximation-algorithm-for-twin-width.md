# FPT approximation of twin-width

Is there a computable function $f$ and an algorithm that, given a graph $G$ on $n$ vertices and an integer $k$, runs in time $f(k)\,n^{O(1)}$ and either outputs a contraction sequence of width at most $f(k)$ or correctly reports that the twin-width of $G$ exceeds $k$? Deciding twin-width at most $4$ is NP-complete.

A *trigraph* on a finite vertex set has each pair of distinct vertices joined by a black edge, a red edge, or neither; a finite simple graph is a trigraph with no red edges. *Contracting* two distinct vertices $u, w$ replaces them by a new vertex $z$; for every other vertex $x$, the pair $xz$ is black if $xu$ and $xw$ were both black, absent if both were absent, and red otherwise, while all other pairs are unchanged. A *contraction sequence* of a graph $G$ with $n \ge 1$ vertices is a sequence of trigraphs $G = G_n, G_{n-1}, \dots, G_1$ in which each $G_{i-1}$ arises from $G_i$ by one contraction. Its *width* is the maximum number of red edges at a single vertex over all trigraphs in the sequence, and the *twin-width* $\operatorname{tww}(G)$ is the least width of a contraction sequence of $G$.

**Open question.** Are there computable functions $f, g$, a constant $c$ and an algorithm that, on input a graph $G$ with $n$ vertices and an integer $k \ge 0$, runs in time $g(k)\,n^{c}$ and either outputs a contraction sequence of $G$ of width at most $f(k)$ or correctly reports that $\operatorname{tww}(G) > k$?

## Depends on

- [Twin-width via red graphs](../logical-structure-of-graph-classes/flip-width-containments/twin-width.md)

## Proof depends on

None.

## What would settle it

An algorithm with the stated guarantee settles it positively; combined with the first-order model checking algorithm of Twin-width I, it would make first-order model checking fixed-parameter tractable on every class of bounded twin-width without a contraction sequence in the input. A proof that no such algorithm exists unless a standard complexity assumption fails, for example by a gap-producing hardness reduction for twin-width, settles it negatively under that assumption.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Bonnet, Kim, Thomassé and Watrigant introduced twin-width, showed that first-order model checking runs in time $f(\varphi, d)\,n$ when a contraction sequence of width $d$ is given, and asked for such approximation algorithms. Bergé, Bonnet and Déprés proved that deciding $\operatorname{tww}(G) \le 4$ is NP-complete, so exact computation for fixed small $k$ is hard and only approximation can be fixed-parameter tractable unless $\mathrm{P} = \mathrm{NP}$.

## Sources

- É. Bonnet, E. J. Kim, S. Thomassé and R. Watrigant, "Twin-width I: tractable FO model checking", *Journal of the ACM* 69 (2022); arXiv:2004.14789v1.
- P. Bergé, É. Bonnet and H. Déprés, "Deciding twin-width at most 4 is NP-complete", ICALP (2022); arXiv:2112.08953.
