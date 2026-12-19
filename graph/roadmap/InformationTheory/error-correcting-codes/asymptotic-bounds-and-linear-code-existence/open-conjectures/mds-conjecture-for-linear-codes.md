# MDS conjecture on the length of linear MDS codes

Let $q$ be a prime power and $2\le k\le q$. Does every linear $[n,k]_q$ code with minimum distance $n-k+1$ have $n\le q+1$, except that $n\le q+2$ when $q$ is even and $k\in\{3,q-1\}$? Ball proved that this holds when $q$ is prime; for other prime powers it is open in general.

A linear $[n,k]_q$ code is a $k$-dimensional subspace $C\subseteq\mathbb{F}_q^n$. Its minimum distance $d$ satisfies the Singleton bound $d\le n-k+1$, and $C$ is maximum distance separable (MDS) when equality holds; equivalently, some (hence every) $k\times n$ generator matrix of $C$ has every $k$ of its columns linearly independent over $\mathbb{F}_q$.

The conjecture states: for every prime power $q$ and every integer $k$ with $2\le k\le q$, every linear $[n,k]_q$ MDS code satisfies

$$
n\le\begin{cases}q+2, & q\text{ even and }k\in\{3,q-1\},\\ q+1, & \text{otherwise.}\end{cases}
$$

The range of $k$ matters: for $k=1$ the repetition codes are MDS of every length, and for $k\ge q$ the only MDS codes besides trivial ones have $n\le k+1$. The bounds are attained: doubly extended Reed–Solomon codes are $[q+1,k]_q$ MDS codes for $1\le k\le q+1$, and for even $q$ hyperovals give $[q+2,3]_q$ MDS codes, whose duals are $[q+2,q-1]_q$ MDS codes. Geometrically the statement bounds the size of arcs in the projective space $\mathrm{PG}(k-1,q)$.

## What would settle it

A proof of the displayed bound for every $q=p^h$ with $h\ge2$ and every $k$ with $2\le k\le q$ settles it positively. A linear MDS code with $2\le k\le q$ and $n=q+2$ outside the exceptional cases, or with $n=q+3$, refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Segre proved the case $k=3$, $q$ odd, where every $(q+1)$-arc of the plane is a conic. Ball proved the bound $n\le q+1$ whenever $k\le p$ for $q=p^h$, which settles the conjecture for prime $q$; Ball and De Beule extended this to $k\le2p-2$. The remaining open cases have $q$ a proper prime power and $k$ large compared with the characteristic.

## Depends on

- [MDS code](../../generic-reed-solomon-list-decoding-capacity/is-mds.md)

## Proof depends on

None.

## Background

- [Reed-Solomon codes are MDS](../../reed-solomon-codes/min-dist-code.md)

## Sources

- Beniamino Segre, "Curve razionali normali e k-archi negli spazi finiti", *Annali di Matematica Pura ed Applicata* 39 (1955), https://doi.org/10.1007/BF02410779.
- Simeon Ball, "On sets of vectors of a finite vector space in which every subset of basis size is a basis", *Journal of the European Mathematical Society* 14(3) (2012), 733–748, https://doi.org/10.4171/JEMS/316 (states the MDS conjecture and proves it for prime $q$).
- Simeon Ball and Jan De Beule, "On sets of vectors of a finite vector space in which every subset of basis size is a basis II", *Designs, Codes and Cryptography* 65 (2012).
- F. Jessie MacWilliams and Neil J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977 (Chapter 11, on MDS codes).
