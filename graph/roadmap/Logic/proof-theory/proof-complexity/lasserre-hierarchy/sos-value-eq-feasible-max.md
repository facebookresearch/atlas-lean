# Exactness at degree $2n + \max_j \deg \tilde q_j$

For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables, with multilinear reductions $\tilde q_j$, and an admissible
degree $d$ with $d \ge 2n + \max_j \deg \tilde q_j$, the value $\mathrm{SoS}_d$ of the degree-$d$
relaxation equals the true maximum: $\mathrm{SoS}_d = \max_{x \in F} p(x)$ in the extended reals,
where $F$ is the feasible set and the maximum is taken as a supremum. Here $\deg$ is the total
degree, with $\deg 0 = 0$, and the maximum over no constraints is $0$. The feasible set may be
empty; the statement then says $\mathrm{SoS}_d = -\infty$. Fleming, Kothari and Pitassi index the
hierarchy by level, level $t$ meaning total degree $2t$, so their exactness at level $n + \deg(P)/2$
is total degree $2n + \deg(P)$.

## Sources

- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13, 2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$), part (3), stated for systems of polynomial inequalities, with the equalities $q_j = 0$ written as the inequalities $\pm q_j \ge 0$.
