# Exact block error of a perfect single-error code

Fix any codeword in a binary
radius-one perfect code of length $n$. At independent crossover probability $0\le p\le1$,
its block error is $1-(1-p)^n-np(1-p)^{n-1}$. The two subtracted probabilities are the
zero- and one-flip cases. The natural exponent $n-1$ is truncated at zero, harmless at $n=0$
because the entire one-flip term then vanishes.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS gives the perfect packing and the independent bit-flip law separately. Here they are
combined to prove the exact zero-or-one-flip success probability at arbitrary block length.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
