# Normalized Fourier coefficient conditional on an observed residue class

Take the uniform unit vector on the positions $a+jr\lt M$ for $0\le a\lt r\le M$ and apply the
positive-sign discrete Fourier transform. Its coefficient at frequency $x$ is the sum of
$\exp(2\pi i(a+jr)x/M)$ over the fiber, divided by $\sqrt{ML}$, where $L$ is the fiber size.
This is an amplitude after conditioning, not a joint measurement probability.

## Sources

- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007, §20.7.2, register table on p. 426 and equation (7) on p. 427. Here the offset phase is retained and the normalization uses the actual class size.
