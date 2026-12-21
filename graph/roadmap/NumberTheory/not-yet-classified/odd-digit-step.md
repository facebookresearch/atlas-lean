# Odd binomial coefficients and the last binary digit

For natural numbers $n$ and $k$,
the binomial coefficient $\binom nk$ is odd if and only if $k \bmod 2 \le n \bmod 2$ and
$\binom{\lfloor n/2\rfloor}{\lfloor k/2\rfloor}$ is odd. This is Lucas's theorem at the prime $2$
for the last binary digit; it is derived here from Mathlib's
`Choose.choose_modEq_choose_mod_mul_choose_div_nat`.
