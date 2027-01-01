# Ikenmeyer–Mulmuley–Walter: deciding positivity of Kronecker coefficients is NP-hard

Let $S_N$ be the symmetric group on $N \ge 0$ letters. For partitions $\lambda,\mu,\nu$ of $N$, the [Kronecker coefficient](kronecker-coefficients.md) $g(\lambda,\mu,\nu)$ is the complex dimension of the space of $S_N$-equivariant maps from the Specht module of $\nu$ to the tensor product of those of $\lambda$ and $\mu$. Set $g=0$ for partitions of unequal sizes.

Deciding whether $g(\lambda,\mu,\nu)>0$ for partitions given in unary is **NP-hard**: every language in NP has a polynomial-time many-one reduction to this problem. A bitstring is accepted exactly when it decodes under the canonical list and pair encoding to three partitions with positive coefficient. Each partition is a nonincreasing list of positive parts, each part written as a nonempty string of ones. The empty list represents the partition of zero. Malformed inputs are rejected.

Infinitely many triples $(\lambda,\mu,\nu)$ of partitions of equal size have $g(\lambda,\mu,\nu)=0$ despite lying in the **Kronecker cone**, the moment cone of the corresponding representations. For each such triple there is an integer $r \ge 0$ bounding the number of parts of each partition. Pad each partition with zeros to length $r$. The resulting triple of vectors is a finite sum of nonnegative rational multiples of triples obtained in the same way from partitions with at most $r$ parts and positive Kronecker coefficient.

## Sources

- C. Ikenmeyer, K. D. Mulmuley, M. Walter, "On vanishing of Kronecker coefficients", Computational Complexity 26 (2017) 949-992, arXiv:1507.02955.
