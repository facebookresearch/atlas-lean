# Collision-free address set after a given number of keys

Sum over the
possible last addresses in the specified final set. Its earlier keys must have used
every other member of that set, each once. With no keys only the empty set qualifies.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random address functions and collisions, pp. 64–67. Vadhan models sequences of addresses by finite functions. The model here uses one weight function at every draw, as for independent addresses with a common categorical law: `reach` gives the weight of each collision-free final set, and its sum over all sets is the first-repeat survival value.
