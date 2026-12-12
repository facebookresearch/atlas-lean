# Estimating entropy from the KT complexity per sample

Let $(p_x)$ be a family of finite distributions samplable within multiplicative factors $1+\delta$ by polynomial-size circuits for all positive rational $\delta$, with the strings in the support of each $p_x$ all of the same length polynomial in $|x|$. Write $H(p_x)$ for Shannon entropy in bits. For positive-probability outcomes $a$, put $s(a)=-\log_2 p_x(a)$ and let $D(x)=\max_a s(a)-\min_a s(a)$. In particular the maximum here concerns the *least positive* probability, not just the support size.

Let $y$ concatenate $t$ independent samples from $p_x$. For $t$ a sufficiently large polynomial in $|x|$, the quantity $\mathrm{KT}(y)/t$ is a PAC underestimator for $H(p_x)$ with additive deviation $D(x)+o(1)$ as $|x|$ grows.

## Proof idea

Counting bounds the probability of a KT value below the min-entropy. Encoding blocks of samples bounds the KT value above by the max-entropy per sample plus a vanishing overhead. For a distribution uniform on its support, the two entropies coincide.

## Depends on

- [Uniform polynomial-time sampling within a multiplicative factor](../multiplicative-sampling-of-distribution-ensembles.md)
- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [KT complexity and the minimum KT problem MKTP](../kt-complexity-and-mktp.md)
- [One-sided probably-approximately-correct estimators](../one-sided-pac-estimators.md)

## Proof depends on

- [Counting and block encoding for KT estimates](counting-and-block-encoding-for-kt.md)

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, §2.2, Corollary 4.5 and its proof.
