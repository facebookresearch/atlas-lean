# Reed–Solomon recovery of a Reed–Muller table

Let $K$ be a field with $q$ elements and
$L$ a finite extension. Fix a linear bijection $\Phi:L\to K^m$, so $m=[L:K]\ge1$. Let $f$ be a
polynomial in $m$ variables over $K$ whose total degree is at most the natural number $r\lt q$.
Set $b=rq^{\max\{m-1,0\}}$. A univariate polynomial $P$ over $L$ of natural degree at most $b$
has value $f(\Phi(z))$ embedded in $L$ at each input $z$ (zero has natural degree zero).
Enumerate all of $L$ in any order. If a received table on $K^m$ differs from the evaluations of
$f$ in at most $e$ entries, with $2e\lt \max\{q^m-b,0\}$, the Reed–Solomon decoder of dimension
$b+1$ and budget $e$, supplied with any solver of its key equations, returns $P$ on the
reindexed, embedded table. Evaluation through $\Phi^{-1}$ recovers the original symbols.
Since $r\lt q$, the subtraction $q^m-b$ is positive.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.3, Propositions 13.3.4–5 and Corollary 13.3.6, pp. 282–284. This states the extension-degree upper bound and the resulting decoding guarantee, not a time bound.
