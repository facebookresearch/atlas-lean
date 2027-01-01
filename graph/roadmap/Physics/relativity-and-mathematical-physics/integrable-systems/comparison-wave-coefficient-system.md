# Variation of coefficients in the comparison-wave basis

Let $q=q_1+q_2$ on $(0,\infty)$ with real-valued summands. Assume $q_1\in L^1(0,\infty)$, that $q_2$ extends to an absolutely continuous function on every $[0,T]$ with $T>0$, that $q_2'\in L^1(0,\infty)$, and that $q_2(x)\to0$ as $x\to\infty$. The integrability conditions use Lebesgue measure. Fix $\lambda>0$ and choose $R>0$ with $|q_2(x)|\le\lambda/2$ for every $x\ge R$. Let $w_+,w_-$ be the comparison waves for $q_2$ and $\lambda$, and let $B$ be the tail coefficient matrix for these data. Set

$$
U(x)=\begin{pmatrix}w_+(x)&w_-(x)\\w_+'(x)&w_-'(x)\end{pmatrix},\qquad x\ge R.
$$

The relation $\binom{u(x)}{u'(x)}=U(x)a(x)$ gives a bijection between complex solutions of $-u''+qu=\lambda u$ on $[R,\infty)$ and functions $a:[R,\infty)\to\mathbb C^2$ satisfying $a'=Ba$. Here $u$ is continuously differentiable, $u'$ and both components of $a$ are absolutely continuous on every $[R,T]$ with $T>R$, and both equations hold Lebesgue almost everywhere. Primes denote derivatives with respect to $x$.

## Depends on

- [Tail coefficient matrix in the comparison-wave basis](comparison-wave-tail-matrix.md)
- [Comparison waves for a decaying half-line potential](comparison-waves-for-a-decaying-half-line-potential.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Wronskian of the positive-energy comparison waves](wronskian-of-the-positive-energy-comparison-waves.md)
- [Error of the comparison waves in the Schrödinger equation](error-of-the-comparison-waves.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.7, proof of Lemma 9.37, pp. 252–253, change of variables and coefficient system following (9.125); §9.1, p. 217, (9.1) for the solution convention. https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264
