# Admissible degree

For real polynomials $p, q_1, \dots, q_m$ in $n$ variables with
multilinear reductions $\tilde p$ and $\tilde q_j$, in which every power $x_i^a$ with $a \ge 1$
becomes $x_i$, a natural number $d$ is admissible when
$d \ge \max(2, \deg \tilde p, \deg \tilde q_1, \dots, \deg \tilde q_m)$: $2 \le d$,
$\deg \tilde p \le d$ and $\deg \tilde q_j \le d$ for every $j$. Here $\deg$ is the total degree,
with $\deg 0 = 0$.

## Sources

- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13, 2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$), whose part (1) is stated for levels $d \ge \deg(P)$ of a system $P$ of polynomial inequalities. The condition here is on the total degree, for equality constraints, with degrees taken after multilinear reduction.
