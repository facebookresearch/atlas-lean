# Is the five-dimensional kissing number forty?

**Open question.** Is forty the largest number of unit balls in $\mathbb R^5$ that can touch a fixed unit ball externally while the surrounding balls have pairwise disjoint interiors?

Equivalently, let $A(5,1/2)$ be the maximum of $|C|$ over finite sets $C$ of unit vectors in $\mathbb R^5$ such that $\langle x,y\rangle\le 1/2$ for all distinct $x,y\in C$, with the standard inner product. The vectors represent the directions from the fixed ball's center to the surrounding centers. Is $A(5,1/2)=40$?

The [forty-point configuration](forty-le-spherical-code-maximum-five-hal.md) consists of the normalized $D_5$ roots: all coordinate permutations of $(\pm1,\pm1,0,0,0)/\sqrt{2}$ with independent signs. The [semidefinite programming upper bound](spherical-code-maximum-five-half-le-fort.md) is $44$.

## Depends on

- [Admissible spherical codes](../is-spherical-code.md)
- [Spherical code cardinality supremum](../spherical-code-maximum.md)
- [Attainment of the spherical code maximum](../exists-card-eq-spherical-code-maximum.md)
- [Kissing configuration criterion](is-spherical-code-half-iff.md)

## Proof depends on

- [Forty points in a five-dimensional kissing configuration](forty-le-spherical-code-maximum-five-hal.md)

No proof of the conjecture is known in the cited sources.

## Expansion

Does every such $C$ satisfy $|C|\le 40$, or is there a spherical code of $41$ points in $\mathbb R^5$ at cutoff $1/2$? The [criterion for an upper bound](../spherical-code-maximum-le-iff.md) concerns all admissible sets, not just extensions of the $D_5$ configuration.

## References

- H. Cohn and I. Rajagopal, [*Variations on five-dimensional sphere packings*](https://doi.org/10.1007/s00454-026-00841-x), §2, for the proposed value and the forty-point construction.
- P. Boyvalenkov, S. Dodunekov and O. Musin, [*A survey on the kissing numbers*](https://arxiv.org/abs/1507.03631), *Serdica Mathematical Journal* **38** (2012), 507–522, for the spherical-code formulation and bounds.
- H. D. Mittelmann and F. Vallentin, [*High-accuracy semidefinite programming bounds for kissing numbers*](https://arxiv.org/abs/0902.1105), *Experimental Mathematics* **19** (2010), 175–179, for the upper bound.
- Davis, Ivanisvili, Tao and contributors, [Optimization Constants in Mathematics, constant 29](https://github.com/teorth/optimizationproblems/blob/2d4c0317dcb1170f17f5eb1577bf8dbefbeccf50/constants/29a.md).
