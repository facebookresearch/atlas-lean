# Sharp low-order degree for prescribed coordinates

Let $K$ be a field with $q$
elements, $L$ a finite extension, and $\Phi:L\simeq_K K^m$ any linear coordinate bijection.
Fix a natural number $r\lt q$ and put $b=rq^{\max(m-1,0)}$. In fact $m>0$. For each coordinate
$i$, the polynomial $f=X_i^r$ over $K$ has total degree $r$. Its table, viewed on $L$ by
sending $z$ to $f(\Phi(z))$ and embedding the value in $L$, is represented by a univariate
polynomial $P$ of ordinary degree exactly $b$. Here reduced means of degree less than $|L|$.
Every polynomial $Q$ over $L$ with the same evaluations has degree at least $b$, and if $Q$
is reduced, it equals $P$. This includes $r=0$, when the chosen table is constant one.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.3, Proposition 13.3.5, p. 283, states $R_{q,m}(r)=rq^{m-1}$ in the low-order case; §13.4, Exercise 13.19, p. 288, asks for a lower bound via a product with prescribed roots. Here each prescribed coordinate power $X_i^r$ is shown to attain the bound for every linear coordinate bijection, with a unique reduced representative, including $r=0$.
