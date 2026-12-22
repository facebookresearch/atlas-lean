# Randomized straight-line register gates

A gate either writes a fresh unbiased bit, or applies a fixed two-input Boolean truth table
and writes the result. Input locations are read before the destination changes. Reusing a
location denotes wiring to its most recent value, so each write is one new gate of an acyclic
coin circuit. Constants and unary functions can ignore arguments.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text simulates a random-bit circuit gate by gate; the finite overwrite-allowed gate model is defined here.
