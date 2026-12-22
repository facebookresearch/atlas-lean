# Brownian representation from a bracket density

Let $M$ be a real continuous local martingale starting at zero on a filtered probability space satisfying the usual conditions. Suppose its bracket has a nonnegative progressively measurable density $q$ with respect to time. On the product with a space carrying an independent standard Brownian motion $B$, use the usual augmentation of the product of the original filtration and the natural filtration of $B$. There is a standard Brownian motion $W$ for this filtration such that, almost surely for all $t\ge 0$,

$$
M_t=\int_0^t\sqrt{q_s}\,dW_s.
$$

One can take $W$ to integrate $1/\sqrt{q_s}$ against $M$ where $q_s>0$ and to integrate against $B$ with unit coefficient where $q_s=0$.

## Idea

The bracket measures accumulated variance. Dividing by the square root of its density supplies one unit of variance per unit of time, but only while the density is positive. The independent motion supplies the missing variance. Multiplication by $\sqrt q$ then silences exactly that added noise.

## Statements

- [Brownian representation from a bracket density](representation.md)
- [Complementary brackets on the positive and zero sets](complementary-brackets.md)
- [Covariation of stochastic integrals](covariation-of-integrals.md)
- [A continuous local martingale with zero bracket](zero-bracket.md)

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), University of Amsterdam lecture notes, May 17, 2024, §8.1, Proposition 8.1 and its proof, pp. 60–61.
