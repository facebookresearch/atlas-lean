# Cyclic sequences of length $n \ge 1$ with related consecutive entries counted by a trace

Let $r$ be a relation on a finite type $\alpha$, let $M$ be its zero-one matrix, with natural
number entries $M_{ab} = 1$ if $r(a, b)$ and $0$ otherwise, and let $n \ge 1$. Then the number of
sequences $f : \{0, \dots, n-1\} \to \alpha$ with $r(f(j), f(j+1))$ for every $j$, the index
$j + 1$ read modulo $n$, is $\operatorname{tr}(M^n)$: the number of closed walks of length $n$ in
the digraph of $r$.

Stanley takes the edge weights in a commutative ring such as $\mathbb C$, where the weight $1$ on
every edge makes $C_D(n) = \operatorname{tr} A^n$ the number of closed walks of length $n$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1, Theorem 4.7.1 and the proof of Corollary 4.7.3, for the weight $1$ on every edge.
