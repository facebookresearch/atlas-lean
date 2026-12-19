# Donsker-Varadhan process-level large deviations

For an i.i.d. sequence, the empirical process of shifts of the periodized sample path satisfies a large deviation principle on stationary laws whose rate is the specific relative entropy; contraction recovers Sanov's theorem.

**Theorem (Donsker and Varadhan, process level, i.i.d. case).** Let $E$ be a Polish space, $\mu$ a Borel probability measure on $E$, $\Omega=E^{\mathbb Z}$ with the shift $\theta$ and the product topology, and $P=\mu^{\otimes\mathbb Z}$. For $\omega\in\Omega$ and $n\ge1$ let $\omega^{(n)}$ be the $n$-periodic sequence that agrees with $\omega$ on $\{1,\dots,n\}$ and define the empirical process

$$
R_n(\omega)=\frac1n\sum_{k=0}^{n-1}\delta_{\theta^k\omega^{(n)}} ,
$$

a shift-invariant probability measure on $\Omega$. Then the laws of $R_n$ under $P$ satisfy a large deviation principle on the space of shift-invariant probability measures on $\Omega$ with the weak topology, speed $n$ and good rate function the specific relative entropy

$$
H(Q\mid P)=\lim_{k\to\infty}\frac1kH\big(Q|_{\mathcal F_{1,k}}\,\big|\,\mu^{\otimes k}\big),
$$

where $\mathcal F_{1,k}=\sigma(\omega_1,\dots,\omega_k)$ and the limit exists in $[0,\infty]$ by superadditivity. The image of $R_n$ under the one-dimensional marginal map is the empirical measure, and contraction yields Sanov's theorem.

## Expansion

Fix $k\ge2$. For the unperiodized sequence, the sliding blocks $Y_i=(\omega_i,\dots,\omega_{i+k-2})$, $i\ge1$, form a time-homogeneous Markov chain on $E^{k-1}$ whose transition shifts the block and appends a fresh $\mu$-distributed coordinate. The empirical measure of consecutive pairs $(Y_i,Y_{i+1})$, $i\le n-k+1$, is the empirical measure of sliding $k$-blocks, and the pair-empirical-measure LDP for this chain gives an LDP on $\mathcal P(E^k)$ with rate $I_k(\nu)=H(\nu\mid\nu^{(k-1)}\otimes\mu)$ when the first and last $(k-1)$-marginals of $\nu$ agree (and $I_k=\infty$ otherwise), where $\nu^{(k-1)}$ is the first $(k-1)$-marginal: this is the $k$-block entropy cost. The $k$-block marginal of $R_n$, built from the periodized path, differs from the unperiodized sliding-block empirical measure by at most $2k/n$ in total variation, a deterministic discrepancy, so the same LDP holds for it. The Dawson-Gärtner theorem over $k$ gives the LDP for $R_n$ with rate $\sup_kI_k(Q_k)$, which by the chain rule $H(Q_k\mid\mu^{\otimes k})=\sum_{j\le k}I_j(Q_j)$ and monotonicity of $I_j(Q_j)$ in $j$ equals the specific relative entropy. Sanov's theorem is then a consequence, by contraction to $k=1$. Pages needed: specific relative entropy, the pair-empirical-measure LDP for the block chain and the chain rule for relative entropy.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Contraction principle](../contraction-principle/satisfies-ldp-map.md)
- [Dawson-Gärtner projective limit theorem](dawson-gartner-projective-limit-theorem.md)

## Sources

- M. D. Donsker and S. R. S. Varadhan, Asymptotic evaluation of certain Markov process expectations for large time. IV, Communications on Pure and Applied Mathematics 36(2) (1983), 183-212, process-level theorem (i.i.d. case included), <https://doi.org/10.1002/cpa.3160360204>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 6 (The LDP for Abstract Empirical Measures), <https://doi.org/10.1007/978-1-4612-5320-4>
