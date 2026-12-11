# Binary Relative Entropy spec

Binary relative entropy is the sum of the two extended logarithmic terms,
each strictly above negative infinity. In the open unit square it equals the
real formula `p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`.
Its boundary values use the limiting logarithmic conventions: zero numerators
contribute zero, and positive numerators over zero contribute infinity.
It equals the relative entropy between the Bernoulli laws and is nonnegative.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Definition 10.1 (https://tor-lattimore.com/downloads/book/book.pdf); Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (prepublication version of 16 August 2024), Example 2.1, equation (2.6).
