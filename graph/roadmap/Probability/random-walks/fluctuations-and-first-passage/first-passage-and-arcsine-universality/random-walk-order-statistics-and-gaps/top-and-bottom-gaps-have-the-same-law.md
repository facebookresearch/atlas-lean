# Top and bottom gaps of a random walk have the same law

Let $S_0=0$ and $S_j=X_1+\dots+X_j$ be a real random walk whose increments $X_1,X_2,\dots$ are independent with a common law. For $n\ge1$ let $d_{1,n}$ be the difference of the two largest values among $S_0,\dots,S_n$ (the [top gap](order-statistics-and-gaps-of-random-walks.md)) and $L_n$ the difference of the two smallest values (the bottom gap), values being counted with multiplicity. Then $d_{1,n}$ and $L_n$ have the same law for every $n\ge1$. The common law of the increments is arbitrary: it need not be symmetric, have a density or have a mean.

## Expansion

Separate the equality in law of the walk $(S_0,\dots,S_n)$ and its time reversal $(S_n-S_{n-j})_{0\le j\le n}$ from the fact that the top gap of the reversed walk is the bottom gap of the walk.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)

## Proof depends on

None.

## Sources

The equality of the two laws is derived here. The proof is in the commit message. The following reference is for comparison only.

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/abs/2007.13991v2), Eq. (1.7), p. 3, and Corollary 1.4, p. 4 of the authors' version (not read; unverified).
