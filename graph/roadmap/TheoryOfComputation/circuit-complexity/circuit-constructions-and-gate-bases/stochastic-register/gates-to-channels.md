# Fair-coin circuits compile exactly to local stochastic instructions

For a finite list of randomized binary gates on $m$ registers, one compiled channel per gate
produces exactly the same final expectation for every initial register and every real payoff.
In particular one may load input bits, zero the spare locations and measure an output bit.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source states a uniform BPP equivalence; the exact single-channel-per-gate simulation on finite descriptions is proved here.
