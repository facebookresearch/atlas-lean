# Expected payoff of a finite fair-bank circuit directory

From an initial $m$-bit word evaluate a finite list of three-address boxes, with a fresh
collection of three independent $b$-bit banks per box. Select the row by the current addressed
bits and use its first three sampling levels to update the register. The output is the
expected real terminal payoff.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes fair-bit simulation of local probabilities. The bank layout, decoder and three-level evaluator are specified here.
