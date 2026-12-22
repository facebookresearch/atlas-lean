# Conrey's theorem that more than two fifths of zeta zeros lie on the critical line

Conrey proved unconditionally that more than two fifths of the nontrivial zeros of the Riemann zeta function lie on the critical line $\operatorname{Re}(s) = \tfrac{1}{2}$ and are simple.

For the Riemann zeta function,

$$
\liminf_{T \to \infty} \frac{N_0(T)}{N(T)} > \frac{2}{5}
\qquad \text{and} \qquad
\liminf_{T \to \infty} \frac{N_0^*(T)}{N(T)} > \frac{2}{5}.
$$

Conrey (1989, Theorem 1, p. 4; recorded in Bui, Conrey, and Young 2011, Section 1, p. 1) established these bounds by extending the permissible length of the Levinson mollifier from $T^{1/2 - \varepsilon}$ to $T^{4/7 - \varepsilon}$.

## Depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)

## Proof depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)
- [Levinson's theorem that at least one third of zeta zeros lie on the critical line](levinson-one-third-critical-zeros.md)

## Expansion

Break the proof into: (1) formulating the generalized Levinson–Conrey auxiliary differential operator $V(s) = Q\bigl(-\frac{1}{L}\frac{d}{ds}\bigr)\zeta(s)$ for a real polynomial $Q$ with $Q(0) = 1$ and $Q(x) + Q(1 - x) = 1$; (2) estimating the twisted second moment $\int_T^{2T} |\psi V(\tfrac{1}{2} - R/L + it)|^2\,dt$ for a mollifier $\psi$ of length $y = T^\theta$ with $\theta < \tfrac{4}{7}$ by reducing the off-diagonal terms to averages of Kloosterman sums; (3) invoking the Deshouillers–Iwaniec spectral bounds for sums of Kloosterman sums to control the error terms for all $\theta < \tfrac{4}{7}$; and (4) optimizing the polynomials $P$ and $Q$ and shift parameter $R$ to establish the lower bounds $> \tfrac{2}{5}$ for $N_0(T)/N(T)$ and $N_0^*(T)/N(T)$ (Conrey 1989, Theorem 1, p. 4).

## Sources

- J. B. Conrey, *More than two fifths of the zeros of the Riemann zeta function are on the critical line*, [J. Reine Angew. Math. 399 (1989), 1–26](https://doi.org/10.1515/crll.1989.399.1), Theorem 1, p. 4.
- H. M. Bui, J. B. Conrey, and M. P. Young, *More than 41% of the zeros of the zeta function are on the critical line*, [Acta Arith. 150 (2011), 35–64](https://doi.org/10.4064/aa150-1-3) ([arXiv:1002.4127](https://arxiv.org/abs/1002.4127)), Section 1, p. 1, and Theorem 1.1.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Section 14.3 Notes, p. 461.
- J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, [Invent. Math. 70 (1982), 219–288](https://doi.org/10.1007/BF01390728).
