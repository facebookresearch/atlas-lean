# Colour classes of a scaled grid

Let $s$ be a real number and $N$ an integer with $\frac12\le s<1$ and $sN\ge4$; so $N\ge5$, and $N=5$, $s=\frac9{10}$ are allowed. Let $W$ be $\mathbb Z\times\mathbb Z$ or $\mathbb N\times\mathbb N$ with

$$
d\bigl((m,n),(m',n')\bigr)=s\,\bigl(|m-m'|+|n-n'|\bigr),
$$

and for $i,j\in\mathbb Z/N\mathbb Z$ let $C_{i,j}$ be the set of the $(m,n)\in W$ with $m\equiv i$ and $n\equiv j$ modulo $N$. Then:

1. $(W,d)$ is a [metric space](../../is-metric.md), and two points have a distance greater than $0$ and less than $1$ if and only if they agree in one coordinate and differ by $1$ in the other one.
2. Two different points of the same class $C_{i,j}$ have a distance of at least $4$.
3. For $(m,n)\in C_{i,j}$ the point $(m+1,n)$ is the only point of $C_{i+1,j}$ with a distance from $(m,n)$ greater than $0$ and less than $1$, and $(m,n+1)$ is the only such point of $C_{i,j+1}$.

So the classes satisfy the hypotheses of the lemma on [separated classes of points with near successors](grid-from-separated-classes-with-near-successors.md), and for $W=\mathbb N\times\mathbb N$ and $x_0=(0,0)$ the map $g$ given there is the identity.

## Depends on

- [Is Metric](../../is-metric.md)

## Proof depends on

- [A grid from separated classes of points with near successors](grid-from-separated-classes-with-near-successors.md), only for the last sentence

## Expansion

Compare the example with the grids of discs that the survey and the article cited below use.

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, *Spatial logic + temporal logic = ?*, in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, <https://doi.org/10.1007/978-1-4020-5587-4_9>; in the authors' copy Section 3.3, p. 27: background, for grids in metric spaces.
- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, *Logics of Metric Spaces*, *ACM Transactions on Computational Logic* 4 (2003), no. 2, 260–294, <https://doi.org/10.1145/635499.635504>, Lemma 3.2, p. 273: background, for a grid of discs in the Euclidean plane.
- The three items and their proofs are derived here.
