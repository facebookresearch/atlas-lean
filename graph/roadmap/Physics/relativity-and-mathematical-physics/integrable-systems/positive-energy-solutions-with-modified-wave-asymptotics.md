# Positive-energy solutions with modified wave asymptotics

On $(0,\infty)$ let $q=q_1+q_2$ with real-valued summands, where $q_1\in L^1(0,\infty)$ and $q_2$ is absolutely continuous on every $[0,R]$, with $q_2'\in L^1(0,\infty)$ and $q_2(x)\to0$. For each $\lambda>0$, the equation

$$
-u''+qu=\lambda u
$$

has two complex solutions $u_+,u_-$. Here $u,u'$ are locally absolutely continuous and the equation holds almost everywhere. With $w_\pm$ the comparison waves for $q_2$ and $\lambda$, their values and their first derivatives obey the simultaneous limits

$$
\lim_{x\to\infty}\frac{u_\pm(x)}{w_\pm(x)}=1,
\qquad
\lim_{x\to\infty}\frac{u_\pm'(x)}{w_\pm'(x)}=1.
$$

## Depends on

- [Comparison waves for a decaying half-line potential](comparison-waves-for-a-decaying-half-line-potential.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Wronskian of the positive-energy comparison waves](wronskian-of-the-positive-energy-comparison-waves.md)
- [Error of the comparison waves in the Schrödinger equation](error-of-the-comparison-waves.md)

## Expansion

- Prove that, with $q_\pm=q_1\pm i\,q_2'/(2\sqrt{\lambda-q_2})$ and $(u,u')^{\mathsf T}=U_0a$, where $U_0$ has columns $(w_+,w_+')^{\mathsf T}$ and $(w_-,w_-')^{\mathsf T}$ and $a=(a_+,a_-)^{\mathsf T}$, the function $u$ solves $-u''+qu=\lambda u$ for all sufficiently large $x$ if $a'=\frac{1}{W_x(w_-,w_+)}\begin{pmatrix}-q_+&-q_-w_-^2\\ q_+w_+^2&q_-\end{pmatrix}a$ there (Teschl, 2014, §9.7, proof of Lemma 9.37, pp. 252–253).
- Prove that the coefficient matrix of this system is integrable on $[x_0,\infty)$ for some $x_0$ (stated without proof in Teschl, 2014, §9.7, proof of Lemma 9.37, p. 253).
- Prove that this system has a solution $a$ with $a(x)\to(1,0)$ and a solution with $a(x)\to(0,1)$ as $x\to\infty$ (stated without proof in Teschl, 2014, §9.7, proof of Lemma 9.37, p. 253).
- Prove that the two corresponding solutions $u_+$ and $u_-$ obey both limits of the statement (stated without proof in Teschl, 2014, §9.7, proof of Lemma 9.37, p. 253).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, pp. 252–253, Lemma 9.37, (9.124)–(9.125) and its proof; §9.1, p. 217, (9.1) for the solution convention.

## Related topics

- [Jost solutions and scattering data for 1D Schrödinger operators](jost-solutions-and-scattering-data-for-1d-schrodinger.md)
