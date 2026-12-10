# Pairwise-independent hashing by affine maps over GF(2)

Let $n,m$ be nonnegative integers. Draw a matrix $A$ uniformly from $\mathbb F_2^{m\times n}$ and, independently, a vector $b$ uniformly from $\mathbb F_2^m$. The affine map $h(x)=Ax+b$ is pairwise independent: for any distinct inputs $x,x'\in\mathbb F_2^n$ and any outputs $y,y'\in\mathbb F_2^m$,

$$
\Pr\bigl[h(x)=y\ \text{and}\ h(x')=y'\bigr]=2^{-2m}.
$$

In other words, the ordered output pair is uniform on $\mathbb F_2^m\times\mathbb F_2^m$. If $n=0$, there are no distinct inputs. If $m=0$, the unique output pair has probability one.

## Sources

- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-Aug12.pdf), Problem 3.3(1), p. 50 (matrix–vector family).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007, Definition 8.10 and the uniform-pair formulation immediately following it, p. 153.
