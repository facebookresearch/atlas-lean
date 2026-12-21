# Many spanned hyperplanes unless flats cover a fixed fraction of the points

Fix an integer $d\ge 2$ and a fraction $0<\beta<1$. There is a constant $c=c(d,\beta)>0$
such that every set $S$ of $n$ points in $\mathbb{R}^d$, with $n$ sufficiently large
relative to $d$, satisfies at least one of the following:

- Some finite family of positive-dimensional affine flats $F_1,\ldots,F_k$ covers at least
  $\beta n$ points of $S$, and $\sum_{i=1}^k\dim F_i<d$.
- At least $c n^d$ distinct hyperplanes are spanned by $S$.

Source: Thao Do, *Extending Erdős–Beck's theorem to higher dimensions*, Computational Geometry 90 (2020), article 101625, doi:10.1016/j.comgeo.2020.101625; locators as in arXiv:1607.00048v4:
[Theorem 1.6 and the discussion following Remark 1.7, p. 3](https://arxiv.org/pdf/1607.00048v4#page=3).

## Depends on

- [Hyperplanes spanned by a point set](spanned-hyperplane-set.md)

## Proof depends on

- [Beck’s theorem on spanned hyperplanes](beck-hyperplane-dichotomy.md)
- [Spanned hyperplanes from a rich saturated hyperplane](rich-saturated-hyperplane-bound.md)
