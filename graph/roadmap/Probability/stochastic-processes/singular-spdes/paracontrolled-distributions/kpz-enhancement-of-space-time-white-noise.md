# KPZ enhancement of space-time white noise

Space-time white noise on $\mathbb R\times\mathbb T$ has a KPZ enhancement. The renormalized enhancements of its spatial regularizations converge to it in every $L^p$, for suitable renormalization constants.

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, fix $\alpha\in(1/3,1/2)$ and use the notation of the [renormalized KPZ enhancement](kpz-enhancement.md).

- A **space-time white noise** on $\mathbb R\times\mathbb T$ is a centered Gaussian space-time random distribution $\xi$ with covariance $\mathbb E[\xi(t,x)\xi(s,y)]=\delta(t-s)\delta(x-y)$, that is, an isonormal Gaussian process indexed by $L^2(\mathbb R\times\mathbb T)$.
- For a function $\varphi\colon\mathbb R\to\mathbb R$ and $\varepsilon>0$, $\varphi(\varepsilon\mathrm D)\xi=\mathcal F^{-1}(\varphi(\varepsilon\,\cdot)\,\mathcal F\xi)$, where $\mathcal F$ is the spatial Fourier transform.

Let $\xi$ be a space-time white noise on $\mathbb R\times\mathbb T$. Then there exists $\mathbb Y\in\mathcal Y_{\mathrm{kpz}}$ with the following property. For every even, compactly supported $\varphi\in C^1(\mathbb R,\mathbb R)$ with $\varphi(0)=1$ there are constants $c^{(2)}_\varepsilon$ and $c^{(4b)}_\varepsilon$, diverging as $\varepsilon\to0$, such that

$$
\lim_{\varepsilon\to0}\mathbb E\bigl[\|\mathbb Y-\mathbb Y_\varepsilon\|^p_{\mathcal Y_{\mathrm{kpz}}(T)}\bigr]=0\qquad\text{for all }T,p>0,
$$

where $\mathbb Y_\varepsilon=\Theta_{\mathrm{kpz}}(\varphi(\varepsilon\mathrm D)\xi,c^{(2)}_\varepsilon,c^{(4b)}_\varepsilon)$. Moreover

$$
c^{(2)}_\varepsilon=\frac1{4\pi\varepsilon}\int_{\mathbb R}\varphi^2(x)\,dx .
$$

## Depends on

- [Renormalized KPZ enhancement](kpz-enhancement.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Isonormal Gaussian process and Wiener chaoses](../../../stochastic-calculus/stochastic-differential-equations/malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)

## Proof depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Give pages to the steps of the source's Section 9 and list them under Proof depends on:

- the kernels of the driving terms (Section 9.1, p. 71);
- their chaos decomposition and diagrammatic representation (Sections 9.2–9.3, pp. 73–80);
- the bounds on the vertex functions (Section 9.4, pp. 80–84);
- the regularity of the driving terms in the spaces of the enhancement (Section 9.5, pp. 84–92);
- the computation of the diverging constants (Section 9.6, pp. 92–95).

The source proves the convergence for one regularization and passes to the others by dominated convergence (Remark 9.4, p. 70).

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 1, p. 3 (space-time white noise), and Section 2.1, p. 9 (Fourier multipliers);
  - Section 9, Theorem 9.3 and Remark 9.4, p. 70, with the proof in Sections 9.1–9.6, pp. 71–95.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
