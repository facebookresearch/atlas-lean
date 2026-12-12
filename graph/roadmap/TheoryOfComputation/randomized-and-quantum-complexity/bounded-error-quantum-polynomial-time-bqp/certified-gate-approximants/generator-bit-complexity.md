# Bit complexity of a certified gate generator

How many bit operations does it take to produce an exactly unitary Gaussian-rational matrix and its accuracy certificate? Fix the bit encodings of the target gate, of any phase index $k$, and of the positive rational tolerance $\varepsilon$. If the target description has length $L$, the desired time bound is polynomial in $L$ and the requested precision $\max\{0,\lceil\log_2(1/\varepsilon)\rceil\}$. State the accuracy-input convention under which such a bound is to hold, including the cost of reading that input.

Account for all the bits written: the numerators and denominators of the real and imaginary parts of the output entries, and the certificate accompanying the matrix. Give bounds on both the number of bit operations and the encoded output length. A gate count or a count of unit-cost arithmetic operations is not the requested bound.

## Depends on

- [Constructing an encoded gate approximant](encoded-gate-approximant.md)
- [Certificates for a gate approximant](gate-approximant-certificates.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Certified rational approximation of the target constants](../certified-rational-approximation-of-cos-sin-and-1-sqrt-2.md)
- [Snapping approximate values to exact Gaussian-rational unitaries](../snapping-approximate-values-to-exact-gaussian-rational-unita.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §2.2 (size of an approximating circuit).
- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev Algorithm*, [arXiv:quant-ph/0505030v2](https://arxiv.org/pdf/quant-ph/0505030v2), §2, p. 4 (compressed versus explicit output), and §3, p. 7, after Eqs. (8)–(9) (arithmetic precision).
