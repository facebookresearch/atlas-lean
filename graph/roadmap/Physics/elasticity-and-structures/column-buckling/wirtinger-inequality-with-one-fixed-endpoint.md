# Wirtinger's inequality with one fixed endpoint

Let $L>0$. Suppose $u:[0,L]\to\mathbb R$ is absolutely continuous, its almost-everywhere derivative belongs to $L^2(0,L)$, and $u(0)=0$. No value is prescribed at $L$. Then

$$
\int_0^L u(x)^2\,dx\le \frac{4L^2}{\pi^2}\int_0^L u'(x)^2\,dx.
$$

For $u\in C^1([0,L])$, equality holds if and only if there is a real constant $A$ such that

$$
u(x)=A\sin\!\left(\frac{\pi x}{2L}\right)\qquad(0\le x\le L).
$$

## Depends on

- [Absolute continuity on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Singular system of Volterra integration on an interval](../../../Analysis/operator-theory/integral-and-multiplication/volterra-operator/on-l2/singular-system-on-an-interval.md): the norm and first singular functions for integration from zero. The linked result uses complex $L^2$; here the functions are real.
- [Euler equation for a maximizing primitive](euler-equation-for-a-maximizing-primitive.md): the equation for equality in the operator norm bound.

## Sources

- Anton Selivanov and Emilia Fridman, [*An improved time-delay implementation of derivative-dependent feedback*](https://eprints.whiterose.ac.uk/id/eprint/153373/1/StabDelay.pdf#page=3), *Automatica* 98 (2018), accepted manuscript, Lemma 1, p. 2. The inequality is the left-endpoint case with $a=0$, $b=L$, dimension one, weight $W=(1)$ and exponent parameter $\alpha=0$.
- David W. Boyd, [*Best constants in a class of integral inequalities*](https://msp.org/pjm/1969/30-2/pjm-v30-n2-p03-p.pdf#page=6), *Pacific Journal of Mathematics* 30 (1969), §2, Lemma 2(b), (19), p. 371, and (34), p. 375, for the extremal equation with $p=r=2$, $q=0$ and both weights one.
- Silvestru Sever Dragomir, [*Integral inequalities related to Wirtinger's result*](https://vuir.vu.edu.au/46331/8/10.2478_gm-2021-0013.pdf#page=2), *General Mathematics* 29 (2021), no. 2, §1, (2) and the equality statement immediately below it, p. 37, for the $C^1$ case.
