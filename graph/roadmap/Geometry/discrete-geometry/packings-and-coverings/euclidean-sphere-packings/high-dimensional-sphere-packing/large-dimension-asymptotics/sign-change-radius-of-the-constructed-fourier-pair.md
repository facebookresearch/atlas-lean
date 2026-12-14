# Sign-change radius of the constructed Fourier pair, as a statement

This is the statement that there is $\epsilon_0>0$ such that for every fixed $0<\epsilon<\epsilon_0$ and every sufficiently large dimension $d$ there are real radial Schwartz functions $f_-,f_+,f_0$ and a radius $R_{\epsilon,d}>0$ with $f_+>0$ everywhere, with $f_-<0<f_0$ wherever $|x|\ge R_{\epsilon,d}$, and with

$$\widehat{f_-}=f_+,\qquad \widehat{f_0}=f_0,\qquad f_-(0)=f_+(0)>0,\qquad f_0(0)=0,$$

and moreover

$$\lim_{\epsilon\downarrow0}\lim_{d\to\infty}\frac{R_{\epsilon,d}}{\sqrt d}=\frac1{\pi}.$$

The Fourier transform is the one of the [full Cohn–Elkies bound](../full-cohn-elkies-linear-program.md), with kernel $e^{-2\pi i x\cdot\xi}$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, as Theorem 4.1. The source is a preprint; no published version is listed.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §4, Theorem 4.1, p. 11, with the construction outlined in §4.1.
