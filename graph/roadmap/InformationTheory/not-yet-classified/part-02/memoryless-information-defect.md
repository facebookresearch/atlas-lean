# Information lost to dependence between channel outputs

A finite family of memoryless
channel uses on finite input and output alphabets has positive transition rows $W_i$.
Feed them an arbitrary joint input law $p$,
possibly correlated across uses. The sum of the individual input-output mutual informations
minus the mutual information of the whole block equals $D(Q\Vert\prod_i Q_i)$ in nats, where
$Q$ is the joint output law and $Q_i$ its single-coordinate marginals. In particular the gap is
nonnegative and vanishes exactly when the output coordinates are independent.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §6.1, Theorem 6.1(a), (6.1) and its proof, pp. 106–107. The explicit KL gap gives the stated equality criterion. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
