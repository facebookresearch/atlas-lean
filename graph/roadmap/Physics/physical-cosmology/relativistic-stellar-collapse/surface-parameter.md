# Surface Parameter

With `q = 3(C - τ)/(4M)`, the surface parameter is the real power `x = q^(1/3)`.
For `M > 0` and `τ < C` this is the positive cube root; it is zero at `τ = C` or `M = 0`
(the quotient defining `q` is then zero).
For `q < 0`, Mathlib's real power gives `|q|^(1/3) cos(π/3) = |q|^(1/3)/2`,
not a signed cube root or a continuation of the contracting surface.
