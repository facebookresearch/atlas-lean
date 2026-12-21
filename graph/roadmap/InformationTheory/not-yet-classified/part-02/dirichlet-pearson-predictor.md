# The Bayes predictor for forward Pearson loss uses Dirichlet second moments

After observing categorical counts $c_i$ with positive Dirichlet prior parameters $a_i$,
let $b_i=a_i+c_i$ be the posterior shapes, $B=\sum_i b_i$, and $h_i=\sqrt{b_i(b_i+1)}$.
The posterior mean of the forward Pearson loss $\sum_i(\theta_i-q_i)^2/q_i$ over positive
probability predictions $q$ has the unique minimizer $q_i=h_i/\sum_j h_j$. The attained risk
is $(\sum_j h_j)^2/[B(B+1)]-1$. There are finitely many categories and at least one.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.6(d,g), (VI.7), (VI.8), (VI.11), p. 662, asks for posterior Pearson risk and the predictor for a symmetric Dirichlet prior. The exact integral, minimum and uniqueness for arbitrary positive prior shapes and count data are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
