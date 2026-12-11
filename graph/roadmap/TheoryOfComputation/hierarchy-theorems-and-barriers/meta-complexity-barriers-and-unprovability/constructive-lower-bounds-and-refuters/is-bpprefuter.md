# $\mathsf{BPP}$-refuters

Let $f, A : \{0,1\}^* \to \{0,1\}$. A randomized algorithm
given by a polynomial $q$ with natural-number coefficients and a map $R$ from pairs of
bitstrings to bitstrings, run on input $1^n$ with a uniformly random coin string
$r \in \{0,1\}^{q(n)}$ and printing $R(1^n, r)$, is a $\mathsf{BPP}$-refuter for $f$ against $A$
when $R$ is computable in polynomial time, $R(1^n, r)$ is a string of length $n$ for every $n$
and every $r \in \{0,1\}^{q(n)}$, and for infinitely many $n$ the printed string $x$ satisfies
$A(x) \ne f(x)$ with probability at least $2/3$, that is, for at least $\frac{2}{3} 2^{q(n)}$
coin strings $r$.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1.
