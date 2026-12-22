# The free domain lies in the Coulomb multiplier domain

Let $H_0=-\Delta$ have domain $H^2(\mathbb R^3)$ in complex $L^2(\mathbb R^3)$ and let $V_\gamma$ be multiplication by $-\gamma/|x|$ on its maximal $L^2$ domain. For every $\gamma\in\mathbb R$,

$$D(H_0)\cap D(V_\gamma)=D(H_0)=H^2(\mathbb R^3).$$

## Depends on

- [Schrödinger sums with a degree-minus-one perturbation](schrodinger-sums-with-a-degree-minus-one-perturbation.md)
- [The Coulomb multiplier on its maximal domain](maximal-coulomb-multiplier.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md)
- [An essentially bounded multiple of an $L^2$ function is in $L^2$](../../../Analysis/operator-theory/integral-and-multiplication/multiplication-operators-on-l/mem-lp-mul-of-mem-lp-top.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), second edition, AMS Graduate Studies in Mathematics 157 (2014), §10.1, Lemma 10.1 and (10.2), p. 257, and the domain inclusion in the proof of Theorem 10.2, p. 258; §10.2, domain choice after (10.5), p. 258.
- Mathlib, [`MeasureTheory.integrableOn_ball_of_norm_le_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean#L110-L113), for local integrability of $|x|^{-2}$ in dimension three.
