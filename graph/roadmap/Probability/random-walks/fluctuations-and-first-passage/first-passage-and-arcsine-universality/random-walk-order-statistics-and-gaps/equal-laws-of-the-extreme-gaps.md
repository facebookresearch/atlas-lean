# Top and bottom gaps of a random walk have the same law

Let $S_0=0$ and $S_j=X_1+\cdots+X_j$ for $j\ge 1$, where the real
increments $X_1,X_2,\ldots$ are independent random variables on a
probability space with a common law. For an integer $n\ge 1$, rank
$S_0,\ldots,S_n$ in descending order as $M_{1,n},\ldots,M_{n+1,n}$,
counting every occurrence of a value. The top and bottom gaps are

$$
d_{1,n}=M_{1,n}-M_{2,n},\qquad L_n=M_{n,n}-M_{n+1,n}.
$$

Then $d_{1,n}$ and $L_n$ have the same law for every $n\ge 1$. The common
increment law is arbitrary. It need not be symmetric, have a density or
have a mean.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Equality in distribution on possibly different measure spaces](../../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)

## Proof depends on

- [Time reversal of a finite random walk](time-reversal-of-a-random-walk.md)
- [The top gap of a reversed path is the original bottom gap](top-gap-of-a-reversed-path.md)
- [Law of a composition](../../../../foundations/laws-of-random-variables-and-identical-distribut/has-law-comp.md)

## Expansion

Check that the top gap is a Borel function of the position vector even
when positions coincide. Verify that applying this function to the two
walks with equal joint laws and using the pathwise identity gives the
stated equality in distribution.

## Sources

The equality of the two laws is derived here. The proof is in the commit message. The following reference is for comparison only.

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/abs/2007.13991v2), Eq. (1.7), p. 3, and Corollary 1.4, p. 4 of the authors' version (not read; unverified).
