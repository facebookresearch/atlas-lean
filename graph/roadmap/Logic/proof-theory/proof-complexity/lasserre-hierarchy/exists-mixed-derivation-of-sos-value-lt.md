# Sum-of-squares certificates above the relaxation value

For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables with a nonempty feasible set $F$, an admissible
degree $d$ and a real number $c$ above the value of the degree-$d$ relaxation,
$\mathrm{SoS}_d < c$, there are real polynomials $s$,
$g_1, \dots, g_m$ and $h_1, \dots, h_n$ with

$$s + \sum_j g_j \tilde q_j + \sum_i h_i (x_i^2 - x_i) = c - \tilde p,$$

where $\tilde p$ and $\tilde q_j$ are the multilinear reductions of $p$ and $q_j$, $s$ is a sum
of squares of polynomials, and $s$ and every product $g_j \tilde q_j$ and $h_i (x_i^2 - x_i)$
have total degree at most $d$. This is a degree-$d$ sum-of-squares derivation of
$-\tilde p \ge -c$ from no inequalities and the equations $\tilde q_j = 0$.

## Sources

- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13, 2020), Theorem 3.62 in Section 3.2.3.1, proved through Theorem 3.70 in Section 3.3.1.1. Fleming, Kothari and Pitassi state this duality for systems of polynomial inequalities with the certificate side attained, as a maximum; the statement here asks for $\mathrm{SoS}_d < c$ and does not claim attainment.
