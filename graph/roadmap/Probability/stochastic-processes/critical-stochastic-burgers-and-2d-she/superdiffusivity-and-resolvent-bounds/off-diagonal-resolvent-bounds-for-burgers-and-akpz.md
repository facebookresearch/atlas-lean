# Off-diagonal resolvent bounds for the 2D Burgers and AKPZ creation operators

The two cross-pairing terms in the creation-operator quadratic form are controlled by a diagonal free-Laplacian multiplier, with their entire chaos-degree dependence carried by explicit polynomial factors.

For the regularized 2D AKPZ recursion, let $S_m^N$ be the diagonal multiplier at step $m$ and let $c_m>1$ for odd $m$ and $c_m<1$ for even $m$. There is a constant $C_{\mathrm{off}}>1$, independent of the resolvent parameter $\mu$, the coupling $\lambda$, the recursion step, and the Fourier cutoff $N$, such that for every $n$th-chaos vector $\varphi$,

$$
\sum_{i=1}^2\left|\left\langle
(\mu-\mathcal{L}_0(1+c_mS_m^N))^{-1}\mathcal{A}_+^N\varphi,
\mathcal{A}_+^N\varphi\right\rangle_{\mathrm{off},i}\right|
\le \lambda^2C_{\mathrm{off}}\langle(-\mathcal{L}_0)S_{m+1}^{N,\mathrm{off}}\varphi,\varphi\rangle,
$$

where $S_{m+1}^{N,\mathrm{off}}$ is the explicit multiplier of Cannizzaro–Erhard–Toninelli (3.41), including the square of the number operator and the reciprocal logarithmic error factor.

For the regularized 2D stochastic Burgers recursion, the weighted Cauchy–Schwarz bounds of Haunschmid-Sibitz, Lemma 3.4.9, give the corresponding estimates

$$
|\langle \mathcal{A}_+^{N*}Z_1\mathcal{A}_+^N\varphi,\varphi\rangle_{\mathrm{off},1}|
\le \frac{2|\mathfrak{w}|^2(n-1)}{\pi^2}\langle(-\mathcal{L}_0)Z_2\varphi,\varphi\rangle
$$

and

$$
|\langle \mathcal{A}_+^{N*}Z_1\mathcal{A}_+^N\varphi,\varphi\rangle_{\mathrm{off},2}|
\le \frac{|\mathfrak{w}|^2(n-1)(n-2)}{\pi^2}\langle(-\mathcal{L}_0)Z_2\varphi,\varphi\rangle,
$$

under the two pointwise multiplier hypotheses stated there.

## Depends on

- [Diagonal and off-diagonal contractions of the 2D Burgers and AKPZ creation operators](diagonal-and-off-diagonal-contractions-for-burgers-and-akpz.md)

## Proof depends on

- [Diagonal and off-diagonal contractions of the 2D Burgers and AKPZ creation operators](diagonal-and-off-diagonal-contractions-for-burgers-and-akpz.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Lemma 3.10 and (3.40)–(3.51), [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), Lemma 3.4.9 and (3.31)–(3.33), [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
