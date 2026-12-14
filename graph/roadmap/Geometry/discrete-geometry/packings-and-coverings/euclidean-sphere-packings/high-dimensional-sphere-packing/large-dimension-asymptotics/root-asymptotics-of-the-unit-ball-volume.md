# Root asymptotics of the unit ball volume

With $V_d=\pi^{d/2}/\Gamma(d/2+1)$ the volume of the unit ball of $\mathbb R^d$, as the [full Cohn–Elkies bound](../full-cohn-elkies-linear-program.md) writes it,

$$V_d^{1/d}=(1+o(1))\sqrt{2\pi e/d}\qquad(d\to\infty).$$

This follows from Stirling's formula for the gamma function: $\Gamma(d/2+1)^{1/d}=(1+o(1))\sqrt{d/(2e)}$, so $V_d^{1/d}=\sqrt\pi\,(1+o(1))\sqrt{2e/d}$.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md), for $V_d$.
- [Volume real ball eq unit Ball Volume](../admissible-functions-and-fourier-bounds/volume-real-ball-eq-unit-ball-volume.md)

## Sources

- NIST Digital Library of Mathematical Functions, [§5.11, Asymptotic expansions](https://dlmf.nist.gov/5.11), (5.11.3), Stirling's formula for $\Gamma$; with $V_d=\pi^{d/2}/\Gamma(d/2+1)$.
- Used in this form by OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1 (version of 6 August 2026; a preprint), in the last paragraph of the proof of Theorem 3.8, p. 10, which cites the same section of the Digital Library.
