# Terminating coefficients of the regular Coulomb series

Let $\gamma>0$ and $\lambda<0$ be real, and let $\ell$ be a nonnegative integer. Put $k=2\ell+1$ and suppose that $j=\gamma/(2\sqrt{-\lambda})-(\ell+1)$ is a nonnegative integer. The real coefficients of the origin-regular series are specified by

$$
v_0=1,\qquad v_{i+1}=\frac{i-j}{(i+1)(i+k+1)}v_i\quad(i\ge 0).
$$

For every integer $i\ge 0$ they satisfy

$$
v_i=\frac{(-1)^i}{i!}\frac{\binom{j+k}{j-i}}{\binom{j+k}{j}}\quad(0\le i\le j),
\qquad v_i=0\quad(i>j).
$$

## Depends on

- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Binomial coefficients by recursion](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/binomial-coefficient-recursion.md)

## Proof depends on

- [Laguerre polynomial factor for a Coulomb radial state](laguerre-factor-for-coulomb-states.md): the coefficient convention at $n=j+\ell$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=280), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.4, pp. 268–269, the finite sum (10.61) and the coefficient recursion, product and normalized Laguerre polynomial following (10.67) in the proof of Theorem 10.10.
- Physlib, [`PhyslibAlpha.laguerreCoeff_succ_mul`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Mathematics/SpecialFunctions/Laguerre.lean#L106), for the recurrence of the unnormalized Laguerre coefficients when $i<j$.
