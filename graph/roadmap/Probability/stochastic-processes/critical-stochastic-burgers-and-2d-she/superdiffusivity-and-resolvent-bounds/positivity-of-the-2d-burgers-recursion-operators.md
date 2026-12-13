# Positivity and chaos preservation of the 2D stochastic Burgers recursion operators

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md), let $\lambda>0$ and $N\in\mathbb N$. For every $k\ge2$ the recursion operator $\mathcal H_k^N$ is positive: $\langle\mathcal H_k^N\varphi,\varphi\rangle\ge0$ for every $\varphi$, and it maps every chaos into itself, $\mathcal H_k^N(\Gamma L^2_n)\subset\Gamma L^2_n$ for all $n$. Here positive means nonnegative, not strictly positive.

For $k=2$ this is $\mathcal H_2^N=0$. For $k\ge3$ it is Lemma 3.4 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 8; see Sources), which restates Lemma 3.2 of Cannizzaro, Erhard and Toninelli for the AKPZ operators. Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md).

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- For $k=3$: since $(\mathcal A_+^N)^*=-\mathcal A_-^N$ and $\lambda-\mathcal L_0$ is positive,

    $$\langle\mathcal H_3^N\psi,\psi\rangle=\langle(\lambda-\mathcal L_0)^{-1}\mathcal A_+^N\psi,\mathcal A_+^N\psi\rangle=\|(\lambda-\mathcal L_0)^{-1/2}\mathcal A_+^N\psi\|^2\ge0;$$

    this is the computation of Cannizzaro–Erhard–Toninelli's proof of their Lemma 3.2. Chaos preservation follows because $\mathcal L_0$ preserves each chaos, $\mathcal A_+^N$ raises the chaos degree by one and $\mathcal A_-^N$ lowers it by one.
- For $k>3$ the same computation with $\lambda-\mathcal L_0$ replaced by $\lambda-\mathcal L_0+\mathcal H_{k-1}^N$, which is positive by the induction hypothesis, and the same degree count give the claim; Cannizzaro–Erhard–Toninelli write that "the result can be proved inductively using the recursive definition". The source of this page gives no separate proof: it says that its operators are defined in an analogous way and share the basic properties.

## Remarks

The source's claims beyond the statement above. "Lemma 3.4 (Lemma 3.2 from [CET23]). For $k\ge3$, the operators $\mathcal H_k$ are positive definite and such that for all $n\in\mathbb N$ the operator $\mathcal H_k$ maps the $n$-th chaos into the $n$-th chaos." (the source, p. 8, which words the first property as "positive definite"); and the same wording in Lemma 3.2 of Cannizzaro, Erhard and Toninelli (arXiv:2007.12203v3, p. 17), whose proof shows $\langle\mathcal H_3^N\psi,\psi\rangle_{\Gamma L^2}\ge0$. The refereed version of the source was not opened to check the wording.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: §3, Lemma 3.4 (restating Lemma 3.2 of Cannizzaro, Erhard and Toninelli), p. 8. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
- G. Cannizzaro, D. Erhard and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, [arXiv:2007.12203v3](https://arxiv.org/abs/2007.12203v3) (23 September 2021), the open copy read: Lemma 3.2 and its proof, p. 17; published in Comm. Pure Appl. Math. 76 (2023), 3044–3103, whose text was not opened.
