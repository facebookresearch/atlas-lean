# $\mathsf{ZPP}$-refuters

Let $f, A : \{0,1\}^* \to \{0,1\}$. A randomized algorithm
given by a polynomial $q$ with natural-number coefficients and a map $R$ from pairs of
bitstrings to pairs of a boolean and a bitstring, run on input $1^n$ with a uniformly random coin
string $r \in \{0,1\}^{q(n)}$, prints the symbol $\perp$ when the boolean of $R(1^n, r)$ is false
and prints the bitstring of $R(1^n, r)$ when that boolean is true. It is a $\mathsf{ZPP}$-refuter
for $f$ against $A$ when $R$ is computable in polynomial time, every printed bitstring on input
$1^n$ has length $n$, and for infinitely many $n$: with probability $1$, that is, for every coin
string $r$, either $\perp$ is printed or the printed string $x$ satisfies $A(x) \ne f(x)$; and
a string other than $\perp$ is printed with probability at least $2/3$, that is, for at least
$\frac{2}{3} 2^{q(n)}$ coin strings $r$.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1.
