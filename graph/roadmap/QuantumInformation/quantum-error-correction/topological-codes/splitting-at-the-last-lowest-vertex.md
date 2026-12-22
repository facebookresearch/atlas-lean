# Splitting a walk at its last lowest vertex

Let $c_n$ count self-avoiding walks from the origin in $\mathbb Z^2$ and $h_n$ count the
half-space walks among them. For each positive integer $n$,

$$
c_n \le \sum_{k=0}^n h_{k+1} h_{n-k}.
$$

Choose the last index $k$ at which the walk reaches its lowest height. The part after
that vertex stays strictly above it. To handle earlier visits to the same height,
extend the first piece by one step down and reverse it. After translating both
pieces to start at the origin, their lengths are $k+1$ and $n-k$.

## Depends on

- [Counting rooted self-avoiding walks](rooted-self-avoiding-walk-counts.md)
- [Half-space walks on the square lattice](square-lattice-half-space-walks.md)

## Sources

- H. Duminil-Copin, S. Ganguly, A. Hammond and I. Manolescu, [*Bounding the number of self-avoiding walks: Hammersley–Welsh with polygon insertion*](https://arxiv.org/abs/1809.00760v2), Ann. Probab. 48 (2020), 1644–1692, arXiv version 2, §2.2, pp. 7–8, (2.1) and the explanation following it.
