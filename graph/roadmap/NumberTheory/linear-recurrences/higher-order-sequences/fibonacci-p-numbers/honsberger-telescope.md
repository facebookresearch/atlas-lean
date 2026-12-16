# Telescoping sum for Fibonacci-type `p`-sequences

Let $f$ be a sequence of natural
numbers with $f(0) = 0$, $f(r) = 1$ for $1 \le r \le p$ and $f(r) = f(r-1) + f(r-p-1)$ for
$r > p$. Then $f(n+2) + \sum_{j\lt k} f(n+j+2-p) = f(n+k+2)$ for all $n$ and $k$, with truncated
subtraction.
