# Fisher information transforms by the Jacobian on both sides

For a differentiable family of strictly positive masses on a finite alphabet and a
differentiable change of real coordinates, write $A$ for the Jacobian at the new parameter.
In finite dimension the new Fisher matrix equals $A^T J A$, where $J$ is the original
matrix of expected products of log-mass derivatives at the corresponding point. Thus its
Jeffreys density, the square root of the absolute determinant, gains the factor $|\det A|$.
Both coordinate spaces have the same finite dimension; invertibility is unnecessary for
these pointwise identities, which also hold for unnormalized positive weights.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §2.6, Remark 2.3, (2.35), pp. 39–40, gives the Fisher matrix transformation for smooth invertible reparametrizations. Remark 13.4, p. 253, explains Jeffreys prior invariance. This formalization proves the pointwise matrix and determinant identities even for singular Jacobians and unnormalized positive weights. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
