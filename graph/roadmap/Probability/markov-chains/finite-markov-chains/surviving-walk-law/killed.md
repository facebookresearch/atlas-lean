# Step weights killed at departure

Given finite states with decidable equality, time-indexed allowed sets $A_i$ and nonnegative
transition weights $K_i(u,v)$, erase a row at time $i$ if its departure state is forbidden.
The terminal mask must still be applied at the final time.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, inserts a fixed projection into a regular walk. The time-varying departure convention used for the bridge is defined here.
