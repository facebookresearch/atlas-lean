# Bit budget for arbitrary input length and error

Given $n,m$ and $ε>0$, take
$w=1+\lceil\log_2 n\rceil+\lceil\log_2\lceil1/ε\rceil\rceil$ and $s=m+w$; the natural
ceiling logarithm is zero at zero. Over the field of $2^s$ elements, $k=\lfloor n/s\rfloor+1$
padded coefficients suffice. The displayed polynomial-then-affine family uses exactly $3s$
uniform seed bits, gives uniform marginals and satisfies the pointwise $(1+ε)/2^{2m}$ bound
for all distinct inputs. Field labeling is a fixed bijection, not additional random advice.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; asks for O(m+log n+log(1/ε)) random bits. Here the exact count is 3(m+w) for the stated rounded width and padding, without an evaluation-time bound.
