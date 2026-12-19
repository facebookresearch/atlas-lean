# Affine soundness of small-bias BLR sampling

Use a uniform first input, an independent
second input drawn from a nonnegative density of bias at most $\varepsilon$, and the usual
three-query parity check. If the acceptance probability is $(1+\theta)/2$, some affine parity
has correlation at least $\sqrt{\theta^2-\varepsilon}$ with the tested sign function. Equivalently
a Fourier coefficient has at least that magnitude; its sign selects the affine constant.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 6.44, pp. 159–160, gives affine correlation at least $\sqrt{\theta^2-\varepsilon}$ for the derandomized BLR test. With the total real square root used here, a negative radicand gives the trivial zero lower bound, which is included in this proof.
