# Hiding one exceptional position preserves at least the larger of half and square

For two normalized nonnegative laws $p$ and $q$ on a finite alphabet, with $p$ the law of the
exceptional draw and $q$ the law of every other draw as in `excess p q`, take an event $S$ with
nonnegative advantage $d=\sum_{i\in S}p_i-\sum_{i\in S}q_i$ in favor of the exceptional draw.
The both-in-$S$ and neither-in-$S$ tests on the pair, whose signed advantages are the sums of
`excess p q i j` over $i,j\in S$ and over $i,j\notin S$, have absolute advantages whose maximum
is at least $d/2$ and at least $d^2$. For every real $z$ with $0\le z\le 1$ there are functions
$x, y$ on `Bool`, nonnegative and each summing to $1$, with one-draw half-norm
$\frac12\sum_i |x_i-y_i| = z$ and pair half-norm $\frac12\sum_{i,j}|e_{ij}| = \max(z/2, z^2)$,
where $e_{ij}$ is `excess x y i j`.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, event and half-norm variation, p. 169; §2.3.1, sampling, p. 24. Vadhan uses event advantages and a finite half-norm. The universal concealment floor and binary extremizers are proved here.
