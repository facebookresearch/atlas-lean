# Cluster monomials using outside variables avoid the nonnegative quadrant

Let $b,c\in\mathbb Z_{>0}$ satisfy $bc\le 3$. Starting from independent indeterminates $y_1,y_2$ over $\mathbb Q$, define $(y_m)_{m\in\mathbb Z}$ in $\mathbb Q(y_1,y_2)$ by $y_{m-1}y_{m+1}=1+y_m^b$ for odd $m$ and $y_{m-1}y_{m+1}=1+y_m^c$ for even $m$. Fix $j,m\in\mathbb Z$ and $p,q\in\mathbb Z_{\ge 0}$. If at least one factor variable with positive exponent in $y_m^p y_{m+1}^q$ is different from both $y_j$ and $y_{j+1}$, then the Laurent expansion of this product in $y_j,y_{j+1}$ has zero coefficient at every $y_j^r y_{j+1}^s$ with $r,s\in\mathbb Z_{\ge 0}$.

## Depends on

- [Initial cluster of the ambient field](../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md)
- [Rank-two exchange recurrence](rank-two-seq.md)
- [Exchange relation of the rank-two recurrence](rank-two-seq-mul-add-two.md)
- [Laurent polynomials in the initial cluster](../seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md)
- [Laurent phenomenon in rank two](../seed-mutation-and-the-laurent-phenomenon/rank-two-seq-mem-laurent-subalgebra.md)

## Proof depends on

- [Five-periodicity in type $A_2$](rank-two-seq-one-one-periodic.md)
- [Six-periodicity in type $B_2$](rank-two-seq-one-two-periodic.md)
- [Eight-periodicity in type $G_2$](rank-two-seq-one-three-periodic.md)
- [Cluster variables of type $A_2$](rank-two-seq-one-one-laurent.md)
- [Cluster variables of type $B_2$](rank-two-seq-one-two-laurent.md)
- [Cluster variables of type $G_2$](rank-two-seq-one-three-laurent.md)

## Sources

- Paul Sherman and Andrei Zelevinsky, "Positivity and canonical bases in rank 2 cluster algebras of finite and affine types", Moscow Mathematical Journal 4 (2004), 947–974, doi:10.17323/1609-4514-2004-4-4-947-974; arXiv:math/0307082v1, Proposition 2.6, pp. 12–13 (quadrant exclusion); §3, (3.4)–(3.6), p. 14 (explicit Laurent formulas for the direct finite-type check), and proof of (3.3), p. 15 (reinitialization in the chosen cluster).
