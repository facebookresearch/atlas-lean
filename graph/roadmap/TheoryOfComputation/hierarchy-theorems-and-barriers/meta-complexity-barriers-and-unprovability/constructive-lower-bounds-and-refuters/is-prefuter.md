# $\mathsf{P}$-refuters

Let $f, A : \{0,1\}^* \to \{0,1\}$. A map $R$ from bitstrings
to bitstrings is a $\mathsf{P}$-refuter for $f$ against $A$ when $R$ is computable in
deterministic polynomial time, $R(1^n)$ is a string of length $n$ for every $n$, and
$A(R(1^n)) \ne f(R(1^n))$ for infinitely many $n$.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Definition 1.1.
