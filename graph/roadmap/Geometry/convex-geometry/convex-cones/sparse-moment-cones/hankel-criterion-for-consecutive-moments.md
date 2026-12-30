# Hankel criterion for consecutive moments on the unit interval

Let $d$ be a natural number. The [moment cone](moment-cone.md) $M(\{0,1,\dots,d\})\subseteq\mathbb R^{d+1}$ is the closure of the set of moment vectors $\big(\int_{[0,1]}x^j\,d\mu\big)_{0\le j\le d}$ of the finite nonnegative Borel measures $\mu$ on $[0,1]$. A vector $m=(m_0,m_1,\dots,m_d)\in\mathbb R^{d+1}$ lies in $M(\{0,1,\dots,d\})$ if and only if [two Hankel matrices](hausdorff-psd.md) are positive semidefinite:

- for $d=2e$ even, the matrices $\big(m_{i+j}\big)_{0\le i,j\le e}$ and $\big(m_{i+j+1}-m_{i+j+2}\big)_{0\le i,j\le e-1}$;
- for $d=2e+1$ odd, the matrices $\big(m_{i+j+1}\big)_{0\le i,j\le e}$ and $\big(m_{i+j}-m_{i+j+1}\big)_{0\le i,j\le e}$.

For $d=0$ the second matrix is empty, and the condition is $m_0\ge0$. The entries are linear in $m$, so $M(\{0,1,\dots,d\})$ is a spectrahedron.

## Sources

- K. Schmüdgen, *The Moment Problem* (2017), Theorems 10.1 and 10.2, as cited in Theorem 4.1 of the next work.
- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Theorem 4.1, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
