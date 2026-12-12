# Esseen's smoothing inequality

The Kolmogorov distance between a distribution function and a function of bounded variation with bounded derivative is controlled by an integral of the difference of their Fourier-Stieltjes transforms plus a term of order 1/T.

**Theorem (Esseen's smoothing inequality).** Let $F$ be a distribution function on $\mathbb{R}$ and let $G$ be a real function of bounded variation with $G(-\infty)=0$, $G(+\infty)=1$, differentiable with $|G'(x)|\le m$ for all $x$. Let $f(t)=\int e^{itx}dF(x)$ and $g(t)=\int e^{itx}dG(x)$. Then for every $T>0$,

$$
\sup_{x\in\mathbb{R}}|F(x)-G(x)|\le\frac{1}{\pi}\int_{-T}^{T}\frac{|f(t)-g(t)|}{|t|}\,dt+\frac{24\,m}{\pi T}.
$$

## Expansion

Convolve $F-G$ with the Fejér-type kernel $v_T(x)=(1-\cos Tx)/(\pi Tx^2)$, whose Fourier transform is supported in $[-T,T]$; Fourier inversion bounds the smoothed difference by the integral term. A lemma comparing $\sup|F-G|$ with the sup of the smoothed difference, using monotonicity of $F$ and the Lipschitz bound $m$ on $G$, accounts for the $24m/(\pi T)$ term. Pages needed: the smoothing kernel and its Fourier transform, and the comparison lemma between a function and its smoothing.

## Depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Proof depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Inversion formula for characteristic functions](../characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md)

## Sources

- C.-G. Esseen, Fourier analysis of distribution functions. A mathematical study of the Laplace-Gaussian law, Acta Mathematica 77 (1945), 1-125, smoothing lemma, <https://doi.org/10.1007/BF02392223>
- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter V (Estimates of the Distance Between the Distribution of a Sum of Independent Random Variables and the Normal Distribution), <https://doi.org/10.1007/978-3-642-65809-9>
