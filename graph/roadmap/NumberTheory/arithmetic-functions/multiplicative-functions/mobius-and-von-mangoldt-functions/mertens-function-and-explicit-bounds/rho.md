# Chebyshev prime-power remainder

For a real number $x$,
$\rho(x) = \psi(x) - \max(0, \lfloor x \rfloor)$ (using the natural-number floor
$\lfloor x \rfloor_+$, so $\rho(x) = \psi(x) - \lfloor x \rfloor$ for $x \ge 0$ and
$\rho(x) = 0$ for $x < 1$), where $\psi(x) = \sum_{1 \le n \le \lfloor x \rfloor} \Lambda(n)$
is Chebyshev's second function (`Chebyshev.psi`).
