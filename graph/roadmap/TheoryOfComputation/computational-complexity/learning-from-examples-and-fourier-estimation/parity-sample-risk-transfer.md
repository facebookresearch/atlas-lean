# Fixed small-bias queries transfer disagreement risk for bounded-spectrum learning

Take a sign-valued target on uniform $n$-bit strings and a finite nonempty family of sign
hypotheses. Suppose the sums of absolute Fourier coefficients are at most $L$ for the
target and $K$ for each hypothesis. A fixed nonempty finite seed list supplies query
points on which every nonempty parity average has magnitude at most $e\ge0$. For every
hypothesis its query disagreement differs from its uniform error by at most $eLK/2$.
Some hypothesis minimizes query disagreement, and its uniform error is within $eLK$ of
every competitor's. No randomness or runtime bound for finding the minimizer is assumed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Lemma 6.38, p. 157. The lemma controls expectation under a small-bias distribution. Applying it to the product of target and hypothesis (Fourier 1-norm at most $LK$), the two-sided risk transfer and the guarantee for the minimizer are proved here. Theorem 6.42, p. 158, is the related deterministic-learning theorem; its algorithm and time bound are not formalized.
