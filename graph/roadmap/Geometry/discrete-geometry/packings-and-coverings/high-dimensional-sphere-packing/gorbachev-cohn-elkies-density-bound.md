# The Gorbachev–Cohn–Elkies density bound

Let $\Delta_d$ be the supremum of the upper densities of packings of radius-$1/2$ balls in $\mathbb R^d$, let $v_d$ be the volume of the unit ball, and let

$$\mathcal A_d=\{f\in\mathcal S(\mathbb R^d;\mathbb R)\ :\ \widehat f(0)>0,\ \widehat f\ge0\ \text{on}\ \mathbb R^d,\ f\le0\ \text{on}\ \{|x|\ge1\}\}$$

be the admissible functions, the Fourier transform being the one of the [full Cohn–Elkies bound](full-cohn-elkies-linear-program.md), with kernel $e^{-2\pi i x\cdot\xi}$. Every $f\in\mathcal A_d$ bounds the density: $\Delta_d\le v_d f(0)/(2^d\widehat f(0))$. Taking the infimum,

$$\Delta_d\ \le\ \mathrm{LP}_d\ =\ \frac{v_d}{2^d}\inf_{f\in\mathcal A_d}\frac{f(0)}{\widehat f(0)} .$$

The bound is due to Gorbachev and, independently, to Cohn and Elkies; it is read here in the form (2) to (4) of the preprint below, which attributes it to D. V. Gorbachev, *Extremal problem for entire functions of exponential spherical type* (2000), and to H. Cohn and N. Elkies, "New upper bounds on sphere packings I", *Annals of Mathematics* 157 (2003), 689–714, <https://doi.org/10.4007/annals.2003.157.689>. Those two papers were not read here.

## Depends on

- [Upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md)
- [Full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §1, the definitions (2) and (3) and the bound (4), p. 2, with the attribution of Remark 1.5.
