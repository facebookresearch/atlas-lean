# Information bounds the bias of an adaptively selected score

Take a jointly sampled finite data vector and finite index, with positive marginal masses
and arbitrary dependence. Each index labels a real score of the vector. Center each score
by its own data-marginal mean and assume its moment generating function is bounded by
$\exp(s t^2/2)$ for every real $t$, with $s>0$ common to the scores. The absolute mean of
the selected centered score is at most $\sqrt{2sI}$, where $I$ is the mutual information
in nats between data and index. Equivalently, the joint and independent-pair expectations
of the uncentered score differ by at most that amount. Joint masses may vanish.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part I, (I.18) and Exercise I.56, p. 188. The book asks about a dependence bias for subgaussian scores and a countable random choice. The finite centered-score statement with positive marginals and a common moment-generating-function proxy, in nats, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
