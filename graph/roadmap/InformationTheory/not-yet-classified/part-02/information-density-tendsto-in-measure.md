# Law of large numbers for information density

Use a finite discrete memoryless channel
$W$ with iid input law $p$. For the iid input-output pairs $(X_j,Y_j)$ of joint law $p(x)W(y|x)$,
let $q$ be the output marginal. As $n$ tends to infinity, the block information density divided
by $n$, the average of $\log_2(W(Y_j|X_j)/q(Y_j))$, converges in probability to the mutual
information in bits. The ratio is needed only on the support of the joint law.

## Sources

- Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version of August 16, 2024, Definition 18.1, Proposition 18.2, and the proof of Theorem 19.8.
