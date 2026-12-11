# Pairwise-independent hashing by affine maps over GF(2)

Let $n,m$ be nonnegative integers. Draw a matrix $A$ uniformly from $\mathbb F_2^{m\times n}$ and, independently, a vector $b$ uniformly from $\mathbb F_2^m$. The affine map $h(x)=Ax+b$ is pairwise independent: for any distinct inputs $x,x'\in\mathbb F_2^n$ and any outputs $y,y'\in\mathbb F_2^m$,

$$
\Pr\bigl[h(x)=y\ \text{and}\ h(x')=y'\bigr]=2^{-2m}.
$$

In other words, the ordered output pair is uniform on $\mathbb F_2^m\times\mathbb F_2^m$. If $n=0$, there are no distinct inputs. If $m=0$, the unique output pair has probability one.

## Sources

- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, Problem 3.3(1), p. 74, asks for pairwise independence of the binary affine matrix–vector family. The uniform pair probability and the zero-dimensional cases are established here.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007, Definition 8.10 and following paragraph, p. 153, for the definition by uniformity of the output pair, not a proof for the matrix–vector family. The exponent here uses the output dimension.
