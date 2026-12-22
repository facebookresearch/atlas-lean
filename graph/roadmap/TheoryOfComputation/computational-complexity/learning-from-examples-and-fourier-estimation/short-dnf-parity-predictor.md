# A weak parity predictor for a small DNF

On $n$ uniform sign bits, let a disjunction
consist of $s>0$ terms. A term requires agreement with an assigned sign pattern on a subset
of coordinates. Label inputs by $+1$ when the formula is true and by $-1$ otherwise. There
is a set $S$ with $2^{|S|}\le4s$ whose parity coefficient has magnitude at least $1/(4s)$.
Consequently one of the two signed parity predictors on $S$ has accuracy at least
$1/2+1/(8s)$, including the possibility of a constant predictor. This is an existence
statement, not a search-time bound.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 4.4(a–b), pp. 107–108, asks for a parity of degree at most $\log_2 s+O(1)$ and correlation magnitude $\Omega(1/s)$ and a weak-learning algorithm. The finite cutoff, correlation constant and accuracy bound for the predictor are proved here.
