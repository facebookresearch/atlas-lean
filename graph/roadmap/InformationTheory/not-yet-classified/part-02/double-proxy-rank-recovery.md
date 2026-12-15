# Two imperfect proxy labels recover true rank concordance at known prevalence

Use an antisymmetric ranking score between two feature values, giving tied pairs zero. At each
true class, the proxies are independent of one another and of the feature. Both proxies have
higher positive rates in the positive class. The product of their unnormalized concordances,
divided by their covariance and the class-indicator variance, is the squared true concordance.
Its sign is the sign given by either proxy. The two proxies' error rates need not be known.
For ordinary signed wins the true concordance is twice the tie-adjusted AUC minus one.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise III.11, p. 331 (binary labels and score-based testing). Proved here: rank-score recovery using proxy agreement and the known class fraction. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
