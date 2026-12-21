# Seeded polynomial hash with a fresh affine second stage

Over a field labeled by
$m + w$ bits, split the seed into three independent blocks $a,b,c$. Evaluate the polynomial
of $k$ padded blocks of the input at $a$. Return the first $m$ label bits of $bP_x(a)+c$.
The coefficient map is injective on $n$-bit inputs when $n≤k(m + w)$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; suggests a pairwise-independent hash after evaluation; here it is an independent affine map followed by an m-bit projection, using three field blocks.
