# Variation of constants for the Schrödinger equation

Let $I=(a,b)$ with $-\infty\le a<b\le\infty$. Let $q:I\to\mathbb R$ and $g:I\to\mathbb C$ be Lebesgue integrable on every compact subinterval of $I$. Fix $z\in\mathbb C$ and $c\in I$. A solution is a differentiable function $u:I\to\mathbb C$ such that $u$ and its pointwise derivative $u'$ are absolutely continuous on every compact subinterval of $I$ and the differential equation holds Lebesgue-almost everywhere on $I$. Suppose $u_1,u_2$ solve $-u''+qu=zu$ and satisfy $u_1u_2'-u_1'u_2=1$ on $I$. The solutions of $-f''+qf-zf=g$ are exactly the functions obtained by taking $\alpha,\beta\in\mathbb C$ in

$$f(x)=u_1(x)\left(\alpha+\int_c^x u_2(t)g(t)\,dt\right)+u_2(x)\left(\beta-\int_c^x u_1(t)g(t)\,dt\right),\qquad x\in I.$$

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.1, Lemma 9.2, equation (9.10), p. 219 (specialized to unit coefficients for the derivative and measure); https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
