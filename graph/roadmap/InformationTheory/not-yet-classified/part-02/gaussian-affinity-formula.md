# Hellinger affinity of two scalar Gaussian laws

Let $p,q$ be Gaussian densities with means $a,b$ and positive variances $v,w$. Their affinity
$B=\int\sqrt{pq}$ is $\sqrt{2\sqrt{vw}/(v+w)}\exp(-(a-b)^2/(4(v+w)))$, and the squared
Hellinger distance in the convention $\int(\sqrt p-\sqrt q)^2$ is $2-2B$. In fact the
normalized density $\sqrt{pq}/B$ is Gaussian with mean $(aw+bv)/(v+w)$ and variance
$2vw/(v+w)$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.7, (7.41) and the covariance formula following it, p. 134, gives the squared Hellinger distance; (7.5), p. 117, relates it to affinity. This formalization also proves the pointwise Gaussian factorization of the geometric mean of the two scalar densities. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
