# The Gorbachev–Cohn–Elkies density bound

Let $\Delta_d$ be the supremum of the upper densities of packings of radius-$1/2$ balls in $\mathbb R^d$, let $v_d$ be the volume of the unit ball, and let

$$\mathcal A_d=\{f\in\mathcal S(\mathbb R^d;\mathbb R)\ :\ \widehat f(0)>0,\ \widehat f\ge0\ \text{on}\ \mathbb R^d,\ f\le0\ \text{on}\ \{|x|\ge1\}\}$$

be the admissible functions, the Fourier transform being the one of the [full Cohn–Elkies bound](full-cohn-elkies-linear-program.md), with kernel $e^{-2\pi i x\cdot\xi}$. Every $f\in\mathcal A_d$ bounds the density: $\Delta_d\le v_d f(0)/(2^d\widehat f(0))$. Taking the infimum,

$$\Delta_d\ \le\ \mathrm{LP}_d\ =\ \frac{v_d}{2^d}\inf_{f\in\mathcal A_d}\frac{f(0)}{\widehat f(0)} .$$

The bound is due to Gorbachev and, independently, to Cohn and Elkies. Cohn and Elkies state it for the center density: an admissible $f$, not identically zero, with $f\le0$ for $|x|\ge1$ and $\widehat f\ge0$ everywhere bounds the center density of $n$-dimensional sphere packings by $f(0)/(2^n\widehat f(0))$; multiplying by the volume $v_d$ of the unit ball gives the form above.

## Depends on

- [Upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md)
- [Full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md)

## Sources

- H. Cohn and N. Elkies, "New upper bounds on sphere packings I", *Annals of Mathematics* 157 (2003), 689–714, <https://doi.org/10.4007/annals.2003.157.689>; read in [arXiv:math/0110009](https://arxiv.org/abs/math/0110009), §3, Theorem 3.1 with its admissibility hypotheses, whose published numbering and text were not checked.
- D. V. Gorbachev, *Extremal problem for entire functions of exponential spherical type, connected with the Levenshtein bound for the density of a packing of $\mathbb R^n$ by balls* (2000), as cited by the preprint below; not read here.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §1, the definitions (2) and (3) and the bound (4), p. 2, with the attribution of Remark 1.5.
