# Quadratic form of a Kronecker product on a vectorized matrix

Let $Q_1 \in \mathbb R^{m \times m}$ and $Q_2 \in \mathbb R^{n \times n}$ be any real square matrices, and
let $Q = Q_1 \otimes Q_2$ be their [Kronecker product](kronecker.md), the $mn \times mn$ matrix with rows and columns
indexed by the pairs $(j, i)$ with $j \le m$ and $i \le n$ and entries $Q_{(j, i), (j', i')} = (Q_1)_{jj'} (Q_2)_{ii'}$.
For $X \in \mathbb R^{n \times m}$ let $\operatorname{vec} X$ be its [vectorization](vec.md), with entries
$(\operatorname{vec} X)_{(j, i)} = X_{ij}$, so that the columns of $X$ are stacked. Then

$$(\operatorname{vec} X)^{\mathsf T} Q \operatorname{vec} X = \operatorname{tr}(X^{\mathsf T} Q_2 X Q_1^{\mathsf T}).$$

## Depends on

- [Kronecker product of matrices](kronecker.md)
- [Vectorization of a matrix](vec.md)
- [Trace of a square matrix](../../linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [Kronecker product acting on a vectorized matrix](kronecker-mul-vec-vec.md)
- [Dot product of vectorized matrices](vec-dot-product-vec.md)

## Sources

- J. H. Manton, R. Mahony and Y. Hua, "The geometry of weighted low-rank approximations", *IEEE Transactions on Signal
  Processing* 51(2) (2003), 500–514, <https://doi.org/10.1109/TSP.2002.807002>: the weighted norm, equation (1), p. 500;
  the identity, in the sentence before Theorem 3, p. 503; the identities (31) and (33) used in Appendix A, p. 511. Copy
  read: the publisher's PDF in the University of California eScholarship repository,
  <https://escholarship.org/uc/item/08m9c4z6>.
