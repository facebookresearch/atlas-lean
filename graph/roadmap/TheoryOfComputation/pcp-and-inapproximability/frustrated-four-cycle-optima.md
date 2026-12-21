# The signed four-cycle separates Boolean assignments from unit-vector assignments

Require agreement on the edges $01,12,23$ and disagreement on $30$, giving all four
constraints equal weight. The optimal Boolean score is $3/4$. In the vector relaxation,
a signed edge of sign $s$ earns $(1+s\langle u,v\rangle)/2$ for unit vectors $u,v$.
The largest possible relaxed score is $1/2+\sqrt2/4$: it bounds every real inner-product
space and is attained already in the Euclidean plane.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 11.35(a–c), p. 379, which asks for the Boolean and vector optima of the signed four-cycle and their connection to the Max-E2-Lin approximation gap. Both optima of this instance and a planar attaining assignment are proved here, not an approximation guarantee for every instance.
