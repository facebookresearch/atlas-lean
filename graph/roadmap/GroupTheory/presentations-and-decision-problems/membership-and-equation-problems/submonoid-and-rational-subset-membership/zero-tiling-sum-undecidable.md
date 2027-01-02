# Undecidability of the zero tiling sum problem

Let $E$ be the set of undirected unit horizontal and vertical edges of the integer lattice
$\mathbb Z^2$. Take a finite color set $C$ with a distinguished color $c_0$ and a set
$T\subseteq C^4$ of tiles. The four entries of a tile give the colors of its north, east,
south and west sides, in that order.

A copy of a tile at $p\in\mathbb Z^2$ occupies the unit square with southwest corner $p$.
It contributes an integer function on $E\times C$. At each side with edge $e$ and color
$c\ne c_0$, the value at $(e,c)$ is $+1$ for a north or east side and $-1$ for a south or
west side. All other values are zero. A *tiling sum* is a finite pointwise sum of these
functions, allowing repeated tiles and repeated positions. The empty sum is zero.

There exist fixed $C,c_0,T$ for which no algorithm decides, given a finitely supported
function $f_0:E\times C\to\mathbb Z$ by its nonzero entries, whether some tiling sum $f$
satisfies $f_0+f=0$.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), for the individual tile only
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Lohrey and B. Steinberg, *Tilings and Submonoids of Metabelian Groups*, Theory of Computing Systems 48 (2011), 411–427, read in [arXiv:0903.0648v1](https://arxiv.org/abs/0903.0648v1), §3, pp. 6–7, equation (1) and the problem following it, Theorem 7, pp. 8–13, and the proof of Theorem 4, p. 14, for the fixed tile set.
