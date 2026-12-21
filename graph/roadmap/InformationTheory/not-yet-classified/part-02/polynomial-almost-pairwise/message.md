# Polynomial of padded input blocks

A labeling $φ:F≃\{0,1\}^{m + w}$ turns each block
into a coefficient of a polynomial of degree below $k$. Read the $n$ input bits in order,
using false for padding; $n≤k(m + w)$ ensures that no input bits are lost. Block zero supplies
the constant coefficient.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; the hint treats field vectors as coefficients; here n bits are packed injectively under n≤k(m+w), with false padding and the first block constant.
