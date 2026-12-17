# Clipped Hadamard scores meet the outer weighted-agreement criterion

Let $N>0$ outer positions have a finite alphabet in bijection $\phi$ with binary vectors of
length $t$. Let $u$ be any transmitted outer word and encode each of its symbols using the
homogeneous Hadamard code. Let $r$ contain the $N$ received blocks. Write $\rho$ for the
fraction of all $N2^t$ binary positions in disagreement. Assign to each pair $(i,a)$ the
nonnegative weight $w_{ia}=\max(0,1/2-\delta(r_i,\mathrm{Had}(\phi(a))))$, where $\delta$ is
the relative distance in one block. The score $S=\sum_i w_{i,u_i}$ satisfies
$S\ge N(1/2-\rho)$, and the squared weight $B=\sum_{i,a}w_{ia}^2$ satisfies $B\le N/4$.
For any real multiplier $d\ge0$, the condition $\rho<(1-\sqrt{d/N})/2$ implies $S^2>dB$.
In particular, at outer dimension $k\ge1$, even $\rho\le1/2-\sqrt{k/N}$ gives $S^2>2(k-1)B$.
Here $k-1$ is nonnegative. This certifies the outer weighted score with slack, not a decoder.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.4(2), p. 299. The exercise asks to list-decode the full-length RS–Hadamard concatenation by soft decisions. Here clipping the scores gives S²>dB under a finite error condition for arbitrary transmitted outer words and specializes to d=2(k−1); no decoding algorithm is asserted.
