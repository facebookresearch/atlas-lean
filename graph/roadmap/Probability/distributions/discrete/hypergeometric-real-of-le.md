# Binomial formula for the hypergeometric function when $k \le n$

For natural numbers
$N, K, n, k$ with $k \le n$, the value of `hypergeometricReal N K n k` is
$\binom{K}{k}\binom{N-K}{n-k}/\binom{N}{n}$, with subtraction in $\mathbb N$ and division in
$\mathbb R$ (where $x/0=0$). When $K \le N$ and $n \le N$, this is the probability of drawing
exactly $k$ marked items in $n$ draws without replacement from $N$ items, of which $K$ are marked.
Outside these parameter bounds it is only a numerical extension.
