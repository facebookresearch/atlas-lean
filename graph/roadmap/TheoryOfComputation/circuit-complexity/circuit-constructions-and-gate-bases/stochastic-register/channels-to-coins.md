# Accumulated acceptance error for local stochastic computation

For $T$ listed operations on $m$ bits and any initial register, round each conditional right-branch
probability $p$ down to $\lfloor2 ^ b p\rfloor/2 ^ b$. The resulting circuit uses three independent
$b$-bit fair banks per stage. Each of its eight rows costs at most $7b+115$ Boolean gates,
excluding the shared coins and final eight-way decoder. For payoffs in $[0,1]$, including verdict
indicators, the expected payoff changes by at most $3T/2^b$. For real parameters this is
existence, not an algorithm for extracting digits of unspecified reals. It does not identify
nonuniform circuits with BPP or preserve an exact success threshold without a margin.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses dyadic approximations for uniform polynomial-time computation. The exact bound $3T/2^b$ and $7b+115$ gate-accounting convention per row, excluding the final decoder, are proved here.
