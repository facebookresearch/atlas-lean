# Fano lower bound for estimating a member of a metric packing

Take a uniform prior on $M\ge2$ points of a metric space with pairwise distance at least
$\epsilon>0$. For a nonempty finite observation alphabet suppose every conditional
observation probability is positive. Whatever metric-valued estimator is used, its probability
of error by distance at least $\epsilon/2$ is at least $1-(I+\log 2)/\log M$, where $I$ is
mutual information in nats between the parameter and the observation. The estimate need not
belong to the packing. Multiplying the bound by $\epsilon/2$ also lower-bounds mean distance.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §31.4, proof of Theorem 31.3, pp. 599–600. The uniform prior on a fixed packing gives the mutual-information bound before (31.10) replaces it by channel capacity. Here the mean-distance bound follows by multiplying the tail bound by half the separation. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
