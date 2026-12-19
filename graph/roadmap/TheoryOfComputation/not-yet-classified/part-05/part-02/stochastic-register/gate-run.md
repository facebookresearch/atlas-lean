# Expected payoff of a randomized gate list

From an initial $m$-bit register, each deterministic binary gate updates its destination and a
fresh-coin gate averages over its two updates. A real payoff is evaluated after the final
gate.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source evaluates a Boolean circuit supplied with random coins. The in-place finite-list evaluator is defined here.
