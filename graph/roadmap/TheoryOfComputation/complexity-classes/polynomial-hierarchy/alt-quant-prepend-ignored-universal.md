# Prepending an ignored universal certificate

Let $b:\mathbb N\to\mathbb N$ be a length bound, $k$ a natural number, $x$ a bitstring, and $R$ a
Boolean verifier taking a bitstring and a list of bitstrings. Write $A_b(k,E,R,x)$ for the
alternating bounded certificate statement with $k$ blocks on input $x$, starting existentially
when $E$ is true and universally otherwise. Each block ranges over bitstrings of length at most
$b(|x|)$, and at $k=0$ the predicate is tested on the empty list.

Define $R'(x,W)=R(x,\operatorname{tail}(W))$, where the tail drops the first certificate and the
tail of an empty list is empty. Then

$$
A_b(k+1,\mathrm{false},R',x)\quad\Longleftrightarrow\quad A_b(k,\mathrm{true},R,x).
$$

The first block is universal, and its value does not reach $R$. Its range is nonempty: it
contains the empty bitstring even when the length bound is zero. For $k=0$, the right side
is just $R(x,[])$.

## Sources

- Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17:
  The Polynomial Hierarchy, TU Dresden, 11 December 2023,
  <https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf>, the certificate
  version of the inclusion in Theorem 17.7, using the quantifier convention of Theorem 17.9.
