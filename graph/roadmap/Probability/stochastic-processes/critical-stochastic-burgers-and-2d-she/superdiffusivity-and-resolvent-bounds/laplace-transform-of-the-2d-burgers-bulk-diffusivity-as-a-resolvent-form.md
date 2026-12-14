# Laplace transform of the 2D stochastic Burgers bulk diffusivity as a resolvent form

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md), let $\mathfrak w\ne0$, let $\eta^N$ be the stationary solution of the rescaled regularized equation (the source's (1.5)) started from mean-zero white noise, with $\mathbb E$ the expectation of this stationary process, and let

$$\mathcal D^N(t)=1+\frac{N^2|\mathfrak w|^2}{t}\int_0^{t/N^2}\!\!\int_0^s\!\!\int_{\mathbb T^2}\mathbb E\bigl[\Pi_N{:}(\Pi_N\eta^N)^2{:}(r,x)\,\Pi_N{:}(\Pi_N\eta^N)^2{:}(0,0)\bigr]\,dx\,dr\,ds$$

(the source's (1.6)) and $\mathcal D^N(\lambda)=\int_0^\infty e^{-\lambda t}\,t\,\mathcal D^N(t)\,dt$ for $\lambda>0$ (its (1.7)). Then, with the second-chaos vector $\mathfrak n^N$ and the generator $\mathcal L^N$ of the parameter page,

$$\mathcal D^N(\lambda)=\frac1{\lambda^2}+\frac1{\lambda^2}\,|\mathfrak w|^2\,\bigl\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\bigr\rangle.$$

This is Proposition 3.1 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 7; see Sources), where the inner product is written as $\mathbb E[\tilde{\mathcal N}^N[\eta](\lambda N^2-\mathcal L^N)^{-1}\tilde{\mathcal N}^N[\eta]]$ for the stationary white noise $\eta$ and equals the displayed one because $I$ is an isometry. It is the 2D stochastic Burgers case of the identity of the [Green–Kubo page](bulk-diffusivity-and-green-kubo-resolvent-representation.md), in the source's rescaled variables and with the constant $c_{\rm mod}$ and the normalization made explicit, as on the parameter page. Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md).

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- By the translation invariance of the stationary process, the spatial integral in (1.6) is $\mathbb E\bigl[\tilde{\mathcal N}^N[\eta^N(r)]\,\tilde{\mathcal N}^N[\eta^N(0)]\bigr]$, and by stationarity

    $$\int_0^{t/N^2}\!\!\int_0^s\mathbb E\bigl[\tilde{\mathcal N}^N[\eta^N(r)]\,\tilde{\mathcal N}^N[\eta^N(0)]\bigr]\,dr\,ds=\tfrac12\,\mathbb E\Bigl[\Bigl(\int_0^{t/N^2}\tilde{\mathcal N}^N[\eta^N(s)]\,ds\Bigr)^2\Bigr].$$

- Multiplying (1.6) by $t$ and taking the Laplace transform gives

    $$\mathcal D^N(\lambda)=\int_0^\infty e^{-\lambda t}\Bigl(t+\tfrac12N^2|\mathfrak w|^2\,\mathbb E\Bigl[\Bigl(\int_0^{t/N^2}\tilde{\mathcal N}^N[\eta^N(s)]\,ds\Bigr)^2\Bigr]\Bigr)\,dt,$$

    which is

    $$\lambda^{-2}+\lambda^{-2}|\mathfrak w|^2\,\mathbb E\bigl[\tilde{\mathcal N}^N(\lambda N^2-\mathcal L^N)^{-1}\tilde{\mathcal N}^N\bigr]$$

    by Lemma 5.1 of Cannizzaro, Erhard and Schönbauer, which passes from an expectation along the process to one under the stationary measure (the source cites it without restating it); the identification with the inner product of the Fock space is the isometry $I$ (the source's Remark 2.2).

## Expansion

Break the proof down: state the reduction to the stationary correlation, the Laplace transform of the double integral, and the use of Lemma 5.1 of Cannizzaro–Erhard–Schönbauer, whose statement is not repeated in the source.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024): §1.1 ((1.6)–(1.7)), §3, Proposition 3.1 and its proof, pp. 4 and 7. Numbering and page numbers are those of arXiv:2404.07728v2; the article is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249).
- G. Cannizzaro, D. Erhard and P. Schönbauer, *2D anisotropic KPZ at stationarity: scaling, tightness and nontriviality*, Ann. Probab. 49 (2021), 122–156, Lemma 5.1 (as cited by the source).
