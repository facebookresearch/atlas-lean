# Tail coefficient matrix in the comparison-wave basis

Let $q_1,q_2$ be real-valued on $(0,\infty)$. Assume $q_1\in L^1(0,\infty)$, that $q_2$ extends to an absolutely continuous function on every $[0,T]$ with $T>0$, that $q_2'\in L^1(0,\infty)$, and that $q_2(x)\to0$ as $x\to\infty$. The integrability conditions use Lebesgue measure. Fix $\lambda>0$ and choose $R>0$ with $|q_2(x)|\le\lambda/2$ for every $x\ge R$. Let $w_+,w_-$ be the comparison waves for $q_2$ and $\lambda$. Write $D(x)=w_+(x)w_-'(x)-w_+'(x)w_-(x)$, the nonzero determinant of the matrix whose columns are $(w_+,w_+')$ and $(w_-,w_-')$. For Lebesgue almost every $x>R$, set $r_\pm(x)=q_1(x)\pm i q_2'(x)/(2\sqrt{\lambda-q_2(x)})$, using the positive square root. The tail coefficient matrix for these data is the almost-everywhere defined function $B$ given by

$$
B(x)=\frac{1}{D(x)}\begin{pmatrix}
-r_+(x)&-r_-(x)w_-(x)^2\\
r_+(x)w_+(x)^2&r_-(x)
\end{pmatrix}.
$$

Primes denote derivatives with respect to $x$.

## Depends on

- [Comparison waves for a decaying half-line potential](comparison-waves-for-a-decaying-half-line-potential.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Wronskian of the positive-energy comparison waves](wronskian-of-the-positive-energy-comparison-waves.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.7, proof of Lemma 9.37, pp. 252–253, ordered change of basis and coefficient matrix following (9.125). https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264
