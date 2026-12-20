# Mean payoff of a threshold sampler

At each internal node use a fresh uniform bank of $b$ bits to choose a branch by its
threshold. A leaf returns its real payoff. This recursive average defines the value for every
finite tree.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source samples a local output distribution; the fair-bank tree interpretation is defined here.
