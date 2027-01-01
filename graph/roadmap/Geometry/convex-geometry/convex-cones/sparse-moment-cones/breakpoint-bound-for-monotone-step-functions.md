# Breakpoint bound for moments of monotone step functions

Let $A$ be a finite set of natural numbers and $k$ a natural number. Let $M^{\uparrow}(A)\subseteq\mathbb R^A$ be the [closure of the set of moment vectors](monotone-moments.md) $\big(\int_0^1x^af(x)\,dx\big)_{a\in A}$ of the nonnegative [nondecreasing functions](monotone-densities.md) $f\colon[0,1]\to\mathbb R$. Let $M^{\uparrow}_k(A)$ be the [closure of the set of moment vectors](monotone-step-moments.md) of those among them that are [step functions](step-densities.md) with at most $k$ breakpoints in $(0,1)$. Define $M^{\downarrow}(A)$ and $M^{\downarrow}_k(A)$ in the same way from the nonnegative nonincreasing functions. Then

$$
M^{\uparrow}_k(A)=M^{\uparrow}(A)\quad\text{if and only if}\quad k\ge\lfloor|A|/2\rfloor,
$$

and

$$
M^{\downarrow}_k(A)=M^{\downarrow}(A)\quad\text{if and only if}\quad k\ge\lfloor|A|/2\rfloor.
$$

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), Lemma 2.3, Propositions 2.4 and 2.5, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
