# Finite-block Peres extractor

Depth zero emits the empty word. At depth $t+1$ emit the
direct output, followed by the depth-$t$ outputs for the inequality flags and the equal-pair bits,
in that order.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16 August 2024, §9.4, p. 169, defines the recursion starting at depth one, with the direct, flag and equal-pair outputs in that order. The empty output at depth zero is this definition’s convention. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
