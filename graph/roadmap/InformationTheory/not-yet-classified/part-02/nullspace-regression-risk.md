# An unidentified regression direction makes worst-case coefficient risk infinite

Let $L:E\to F$ be a real linear observation map from a real normed parameter space into a real
normed observation space with a measurable structure; use the Borel sets on $E$. Suppose $L$
annihilates a nonzero vector. Observe $L\theta+Z$, with $Z$ measurable on a probability space
and its law not depending on $\theta$. Every measurable estimator has unbounded worst-case
squared norm error for unrestricted $\theta\in E$. Risk uses the extended nonnegative
integral, so this also covers estimators whose second moment is infinite.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.3(a), (VI.1), p. 660, asks for unbounded coefficient risk for a rank-deficient design with standard Gaussian noise. The normed-space result for arbitrary parameter-independent additive noise and extended risks is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
