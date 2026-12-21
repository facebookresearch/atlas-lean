# Optimal amplitude for one-bit Gaussian sign reconstruction

A centered real Gaussian has positive variance $v$. Record its sign and reconstruct by one
of two opposite numbers, using $a$ on the nonnegative half-line and $-a$ on the negative
half-line. The optimal amplitude is $m=\sqrt{2v/\pi}$. The mean squared distortion at every
real amplitude $a$ is $v(1-2/\pi)+(a-m)^2$, so $m$ is the unique optimum for this sign rule.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §24.1.3, Example 24.1, p. 480, gives the two optimal Gaussian sign reconstruction levels and their minimum squared error. This formalization proves the distortion identity for every real amplitude and hence uniqueness for the fixed sign rule. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
