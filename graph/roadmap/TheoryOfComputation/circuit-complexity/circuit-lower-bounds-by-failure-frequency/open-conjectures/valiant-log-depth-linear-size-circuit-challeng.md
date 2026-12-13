# Valiant's Log-Depth Linear-Size Circuit Challenge

It is open whether some explicit family of functions $f_n : \{0, 1\}^n \to \{0, 1\}^n$ cannot be computed by fan-in-two Boolean circuits of size $O(n)$ and depth $O(\log n)$; Valiant posed this in 1977, and it is open even for linear maps over $\mathbb{F}_2$.

Circuits are over the basis $B_2$ of all two-input Boolean functions, with $n$ inputs and $n$ designated outputs; size counts gates and depth is the longest input-output path. A family $(f_n)$ is explicit when $f_n(x)$ is computable from $x$ in time polynomial in $n$.

**Question.** Is there an explicit family $(f_n)$ with $f_n : \{0, 1\}^n \to \{0, 1\}^n$ such that for all constants $c, d > 0$ there are infinitely many $n$ for which no circuit of size at most $c\, n$ and depth at most $d \log_2 n$ computes $f_n$? Equivalently, $(f_n)$ is not computed by any circuit family of size $O(n)$ and depth $O(\log n)$. The almost-everywhere version, in which such $n$ include all sufficiently large $n$, is stronger and also open.

The question is also asked for linear families: $f_n(x) = M_n x$ over $\mathbb{F}_2$ for an explicit matrix $M_n \in \mathbb{F}_2^{n \times n}$, with circuits restricted to $\mathbb{F}_2$-linear gates or unrestricted. Single-output functions are not the target: the challenge needs $n$ outputs, and a counting argument shows that most families of linear maps need circuits of size $\Omega(n^2/\log n)$.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A positive answer is an explicit family with a proof of the size-depth lower bound. Valiant's graph-theoretic depth reduction shows that an explicit matrix of sufficiently high rigidity gives a linear family with no circuits of size $O(n)$ and depth $O(\log n)$ made of linear gates only; circuits with other gates are not covered ([explicit matrix rigidity](../../../algebraic-complexity/open-conjectures/explicit-matrix-rigidity.md)). A negative answer would show that every explicit family has circuits of size $O(n)$ and depth $O(\log n)$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Valiant's argument shows that removing $O(n/\log\log n)$ edges from any circuit of linear size and logarithmic depth leaves each output depending on few inputs, which turns the challenge into combinatorial statements about rigidity and related graph properties. Superlinear lower bounds of the required kind are not known for any explicit family, linear or not.

## Sources

- L. G. Valiant, "Graph-theoretic arguments in low-level complexity", *Mathematical Foundations of Computer Science 1977*, LNCS 53, 162-176, [doi:10.1007/3-540-08353-7_135](https://doi.org/10.1007/3-540-08353-7_135).
- S. V. Lokam, "Complexity lower bounds using linear algebra", *Foundations and Trends in Theoretical Computer Science* 4(1-2) (2009) 1-155, [doi:10.1561/0400000011](https://doi.org/10.1561/0400000011).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer (2012), [doi:10.1007/978-3-642-24508-4](https://doi.org/10.1007/978-3-642-24508-4).
