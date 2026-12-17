# Stochastic instruction on at most three register locations

Three addresses select the old input triple. A table indexed by that triple gives a conditional
tree of height at most three for its replacement. The three bits are written in address-list
order (the last write wins if addresses repeat). All unlisted registers keep their values.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses three addressed bits and stochastic matrix columns. Repeated addresses, ordered writes and height-three conditional trees are our model.
