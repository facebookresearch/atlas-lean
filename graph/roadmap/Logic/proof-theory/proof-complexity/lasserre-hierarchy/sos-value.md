# Degree-$d$ sum-of-squares (Lasserre) relaxation

For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables with multilinear reductions $\tilde p$ and $\tilde q_j$, and
an admissible degree $d$ (as defined above),

$$\mathrm{SoS}_d = \sup \{ \tilde{\mathbb E}[\tilde p] : \tilde{\mathbb E} \in \mathcal E_d \},$$

where $\mathcal E_d$ is the set of degree-$d$ pseudo-expectations for the equality constraints
$\tilde q_1 = \dots = \tilde q_m = 0$. The supremum is taken in the extended reals
$[-\infty, +\infty]$: it is $+\infty$ when these values are unbounded above, and $-\infty$ when
$\mathcal E_d$ is empty.

## Sources

- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13, 2020), Section 3.2.1 (Definition 3.38, the sum-of-squares relaxation, which the section traces to Shor, Parrilo and Lasserre) and Definition 3.44 (level-$d$, degree-$2d$ pseudo-expectations), which are stated for a system of polynomial inequalities and the even total degree $2d$.
