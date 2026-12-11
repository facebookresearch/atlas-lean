# Soft Bound

The bound `a * s * (1 + Nat.clog 2 T) * (1 + Nat.clog 2 (s * (1 + Nat.clog 2 T))) ^ d`:
the main term `s * (1 + Nat.clog 2 T)` times a factor polylogarithmic in it, with constant `a`
and exponent `d`.
