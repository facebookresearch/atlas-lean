# Rounded Coeff

Round low-degree estimates to the lattice of spacing `2 / 2^k = 2^(1-k)`;
assign zero to higher-degree coefficients. Mathlib's `round` breaks ties upward.
