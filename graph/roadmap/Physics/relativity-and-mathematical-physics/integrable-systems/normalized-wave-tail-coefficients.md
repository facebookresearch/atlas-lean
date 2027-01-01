# Prescribed limits for the comparison-wave coefficients

Let $q_1,q_2$ be real-valued on $(0,\infty)$. Assume $q_1\in L^1(0,\infty)$, that $q_2$ extends to an absolutely continuous function on every $[0,T]$ with $T>0$, that $q_2'\in L^1(0,\infty)$, and that $q_2(x)\to0$ as $x\to\infty$. The integrability conditions use Lebesgue measure. Fix $\lambda>0$ and choose $R>0$ with $|q_2(x)|\le\lambda/2$ for every $x\ge R$. Let $w_+,w_-$ be the comparison waves for $q_2$ and $\lambda$, and let $B$ be the tail coefficient matrix for these data. There exist functions $a_+,a_-:[R,\infty)\to\mathbb C^2$ whose components are absolutely continuous on every $[R,T]$ with $T>R$, and which satisfy $a_\pm'(x)=B(x)a_\pm(x)$ for Lebesgue almost every $x>R$. With primes denoting differentiation with respect to $x$ and limits taken componentwise, these functions satisfy

$$
\lim_{x\to\infty}a_+(x)=\binom{1}{0},\qquad
\lim_{x\to\infty}a_-(x)=\binom{0}{1}.
$$

## Depends on

- [Tail coefficient matrix in the comparison-wave basis](comparison-wave-tail-matrix.md)
- [Comparison waves for a decaying half-line potential](comparison-waves-for-a-decaying-half-line-potential.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Integrability of the comparison-wave coefficient matrix](integrability-of-wave-coefficient-matrix.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.7, Lemma 9.37, pp. 252–253, asymptotics (9.124) and the concluding Gronwall step on p. 253. https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264
