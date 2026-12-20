# Degree-$d$ pseudo-expectation

For real polynomials $f_1, \dots, f_m$ in $n$ variables, a
degree-$d$ pseudo-expectation for the equality constraints $f_j = 0$ is a linear map
$\tilde{\mathbb E} : \mathbb R[x]_{\le d} \to \mathbb R$ on the real polynomials of total degree
at most $d$ such that

* $\tilde{\mathbb E}[1] = 1$;
* $\tilde{\mathbb E}[(x_i^2 - x_i) r] = 0$ for every $i$ and every polynomial $r$ with
  $\deg r + 2 \le d$;
* $\tilde{\mathbb E}[f_j r] = 0$ for every $j$ and every polynomial $r$ with
  $\deg f_j + \deg r \le d$;
* $\tilde{\mathbb E}[s^2] \ge 0$ for every polynomial $s$ with $2 \deg s \le d$.

Here $\deg$ is the total degree, with $\deg 0 = 0$, and $r$ and $s$ range over all real
polynomials in $n$ variables, not only multilinear ones.

## Sources

- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13, 2020), Section 3.2.2.1, Definition 3.44 (level-$d$, degree-$2d$ pseudo-expectations), which defines them for a system of polynomial inequalities, as multilinearizing maps on all real polynomials. The definition here is for equality constraints, on the polynomials of total degree at most $d$.
