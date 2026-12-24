# Exponential lower bound for nonterminating Kummer radial series

Fix integers $\ell \ge 0$ and $k = 2\ell + 1$, and let $j \in \mathbb{R} \setminus \mathbb{N}_0$. Let $v(x) = \sum_{i=0}^{\infty} v_i x^i$ be the power series with $v_0 = 1$ and recursion

$$
v_{i+1} = \frac{i - j}{(i + 1)(i + k + 1)} v_i \qquad (i \ge 0).
$$

For every $\varepsilon \in (0, 1)$, there exist an integer $N \ge 0$, a sign $\sigma \in \{1, -1\}$, a polynomial $p(x)$ of degree at most $N - 1$, and a constant $c > 0$ such that the modified series $\tilde{v}(x) = \sigma v(x) + p(x) = \sum_{i=0}^{\infty} \tilde{v}_i x^i$ satisfies

$$
\tilde{v}_i \ge c \frac{(1 - \varepsilon)^i}{i!} \quad \text{for all } i \ge 0,
\qquad
\tilde{v}(x) \ge c e^{(1 - \varepsilon) x} \quad \text{for all } x \ge 0.
$$

## Depends on

- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Expansion

- Prove that for $j \notin \mathbb{N}_0$, every coefficient $v_i$ is nonzero (used without proof in Teschl, 2014, Section 10.4, p. 269, proof of Theorem 10.10).
- Prove that for $j \notin \mathbb{N}_0$ and every $\varepsilon \in (0, 1)$, there exists an integer $N > \max(j, 0)$ such that $\frac{v_{i+1}}{v_i} \ge \frac{1 - \varepsilon}{i + 1} > 0$ for every $i \ge N$ (stated without proof in Teschl, 2014, Section 10.4, p. 269, proof of Theorem 10.10).
- Prove that if all $v_i$ for $i \ge N$ share a single sign $\sigma \in \{1, -1\}$ and satisfy $v_{i+1}/v_i \ge (1 - \varepsilon)/(i + 1)$, then with $c = \min\bigl(1, N!\,|v_N|/(1 - \varepsilon)^N\bigr) > 0$ and $p(x) = \sum_{i=0}^{N-1} \bigl(c (1 - \varepsilon)^i / i! - \sigma v_i\bigr) x^i$ the modified series $\tilde{v}(x) = \sigma v(x) + p(x)$ has coefficients $\tilde{v}_i \ge c (1 - \varepsilon)^i / i!$ for every $i \ge 0$ (stated without proof in Teschl, 2014, Section 10.4, p. 269, proof of Theorem 10.10).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=281), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.4, p. 269, nonterminating lower-bound estimate in the proof of Theorem 10.10.
