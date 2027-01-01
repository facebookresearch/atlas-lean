# Derivative of particle density with respect to the cutoff

Fix $c>0$. For $q>0$ let $\rho_q$ be the continuous solution of the Lieb equation on $[-q,q]$. The mass $n(q)=\int_{-q}^q\rho_q(k)\,dk$ is differentiable and satisfies

$$
n'(q)=4\pi\rho_q(q)^2.
$$

## Depends on

- [Lieb integral operator on a finite interval](lieb-operator.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Neumann inversion of the Lieb equation](fredholm-inversion.md)

## Expansion

Control variation of the Fredholm solution with its interval, compute the endpoint terms and use symmetry of the resolvent to evaluate the derivative of the integral.

## Sources

- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §7, (7.30), and Appendix D, (D.1)–(D.3), pp. 81–82.
