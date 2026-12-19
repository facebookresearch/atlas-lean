# Normalized binomial sum

For output size $M>0$, target size $0\le t\le M$, degree $D$ and integer cutoff $h$, the
counting formula is the sum of binomial masses at $j=h,\ldots,D$ with success probability
$p=t/M$. Natural subtraction in $D-j$ clips at zero, but every summation index is at most $D$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.1, pp. 286–287; The source uses the Bernoulli tail; here the normalized row count is proved equal to its binomial sum at success probability t/M.
