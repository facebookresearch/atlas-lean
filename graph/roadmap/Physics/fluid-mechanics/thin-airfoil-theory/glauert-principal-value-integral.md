# Glauert's principal-value integral

For every integer $n \ge 0$ and every $\theta_0 \in (0, \pi)$,

$$
\mathrm{p.v.}\!\int_0^\pi \frac{\cos n\theta}{\cos\theta - \cos\theta_0}\,d\theta = \pi\,\frac{\sin n\theta_0}{\sin\theta_0}.
$$

The principal value is the limit as $\varepsilon \to 0^+$ of the sum of the integrals over $[0, \theta_0 - \varepsilon]$
and $[\theta_0 + \varepsilon, \pi]$, on which the integrand is continuous once $\varepsilon < \min(\theta_0, \pi - \theta_0)$;
the statement includes that this limit exists. In particular the principal value is $0$ for $n = 0$ and $\pi$ for
$n = 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945), eq. (7), p. 2, used there with $n - 1$ and $n + 1$ in place of $n$ to solve the
  thin-airfoil equation. Allen credits it to H. Glauert, *The Elements of Aerofoil and Airscrew Theory*
  (Cambridge University Press, 1926), pp. 87–93 (not read; unverified).
