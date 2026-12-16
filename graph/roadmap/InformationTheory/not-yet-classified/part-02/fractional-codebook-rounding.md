# Random rounding of a fractional channel codebook

Let $W(x,y)$ be the probability of
output $y$ on input $x$ for a channel with finite input and output alphabets. Assign each
input a weight $0\le\pi_x\le1$ with $M=\sum_x\pi_x\ge1$. Draw $k\ge0$ codewords independently,
using probabilities $\pi_x/M$. For the resulting codebook $C$, its total decoding success
$S(C)$ sums the largest sampled likelihood $W(x,y)$ at each output $y$, with maximum zero
for an empty codebook. For any assignment $0\le r_{x,y}\le\pi_x$ satisfying
$\sum_x r_{x,y}\le1$ at each output, its fractional success is
$L(r)=\sum_y\sum_x r_{x,y}W(x,y)$. Then $\mathbb E[S(C)]\ge(1-e^{-k/M})L(r)$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §18.7, (18.21) and Theorem 18.15, pp. 368–369. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
