# Wiener–Hopf factorization of $q/(q + \Psi)$ for real Lévy processes

At an independent exponential time $\mathbf{e}_q$, the characteristic function $q/(q + \Psi(\xi))$ of a real Lévy process factors into the characteristic functions of its supremum and its infimum.

Let $X = (X_t)_{t \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md) with characteristic exponent $\Psi$, so that $\mathbb{E}[e^{i \xi X_t}] = e^{-t \Psi(\xi)}$ for all $t \ge 0$ and $\xi \in \mathbb{R}$. Write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$, and let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$, with density $q e^{-qx}$ on $(0, \infty)$, independent of $X$. Then for every $\xi \in \mathbb{R}$,

$$
\frac{q}{q + \Psi(\xi)} = \mathbb{E}\bigl[e^{i \xi X_{\mathbf{e}_q}}\bigr] = \Phi_q^+(\xi)\, \Phi_q^-(\xi),
$$

where $\Phi_q^+(\xi) = \mathbb{E}[e^{i \xi \overline{X}_{\mathbf{e}_q}}]$ and $\Phi_q^-(\xi) = \mathbb{E}[e^{i \xi \underline{X}_{\mathbf{e}_q}}]$ are the [characteristic functions](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md) of the laws of $\overline{X}_{\mathbf{e}_q}$ and $\underline{X}_{\mathbf{e}_q}$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Complex Gamma-type integral](../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/integral-pow-mul-cexp-neg-mul.md)
- [Splitting a Lévy process at its supremum at an independent exponential time](splitting-at-the-supremum-at-an-exponential-time.md)
- [Characteristic function of a sum of independent random vectors](../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)

## Sources

- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), read in arXiv:1011.1790v1, Section 1, formula (2), p. 2 (p. 1802 of the journal), with the same convention for $\Psi$ and $\varphi_q^\pm$ for $\Phi_q^\pm$.
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", identity (2.4), pp. 14–15, which notes that it holds for a general Lévy process.
