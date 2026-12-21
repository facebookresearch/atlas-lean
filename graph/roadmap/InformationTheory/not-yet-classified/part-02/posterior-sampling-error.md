# A posterior draw costs at most twice the optimal classification error

For a finite observation law and a nonempty finite label alphabet, let the truth and the
randomized guess be independent conditional on the observation, both with its posterior law.
The draw's error is the mean of $1-\sum_j p_j^2$, where $p$ is the observed posterior. A
posterior mode minimizes error among all deterministic guesses; its error $e$ bounds the
posterior-draw error between $e$ and $2e$. No factor smaller than two suffices, even for a
single binary posterior. The weighted comparison also holds for unnormalized nonnegative
observation masses.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §17.3, (17.4), p. 347, states the optimality of MAP decoding for equiprobable messages under a given encoder. The finite-label posterior-draw error identity, factor of two and sharpness, including the comparison for unnormalized observation weights, are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here are this formalization’s own.
