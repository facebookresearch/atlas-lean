# One binary mixture represents every finite likelihood-ratio divergence

Let $P,Q$ be laws on a finite alphabet with $Q$ positive throughout. The distribution of
$P_x/Q_x$ under $Q$ is a finite mixture of two-point laws, each itself a nonnegative
likelihood ratio of mean one. The same mixture works for every real generator $f$: averaging
$f$ first over each binary law and then over the mixture gives $\sum_xQ_x f(P_x/Q_x)$.
Thus the mixture weights do not depend on which divergences are compared.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.4, proof of Claim 2 of Theorem 7.13 (Harremoës–Vajda), pp. 128–130. The proof decomposes a finite pair of laws into binary components to compare two divergences. For positive reference weights, this formalization constructs a common mixture explicitly and proves its identity for every real function of the likelihood ratio. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
