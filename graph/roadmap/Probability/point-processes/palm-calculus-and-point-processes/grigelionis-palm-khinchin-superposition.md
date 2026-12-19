# Grigelionis-Palm-Khinchin theorem on superposition of sparse point processes

Superposing many independent sparse point processes produces, in the limit, a Poisson process exactly when single points dominate and multiple points become negligible.

**Theorem (Grigelionis; Palm–Khinchin).** For each $n$ let $N_{n,1},\dots,N_{n,m_n}$ be independent point processes on $[0,\infty)$ forming a null array: $\max_{i\le m_n}\Pr(N_{n,i}(A)\ge1)\to0$ for every bounded Borel $A$. Let $\mu$ be a locally finite diffuse measure on $[0,\infty)$. Then $\sum_{i=1}^{m_n}N_{n,i}$ converges in distribution to a Poisson process with intensity $\mu$ if and only if, for every bounded interval $A$,

$$\sum_{i=1}^{m_n}\Pr\bigl(N_{n,i}(A)\ge1\bigr)\to\mu(A),\qquad \sum_{i=1}^{m_n}\Pr\bigl(N_{n,i}(A)\ge2\bigr)\to0 .$$

In particular, let $F$ be a distribution function on $(0,\infty)$ with $F(0)=0$ and finite mean $m$, and for each $n$ let $N_{n,1},\dots,N_{n,n}$ be independent stationary renewal processes whose interarrival times have the law of $nU$, $U\sim F$ (time-dilated copies of one renewal law). Then $\sum_{i=1}^nN_{n,i}$ converges in distribution to a homogeneous Poisson process of rate $1/m$.

## Expansion

Compute the void probabilities of the superposition as a product over the array and take logarithms, using the null-array property to linearize; the first condition gives Poisson void probabilities and the second excludes multiple points in the limit, and Kallenberg's convergence criterion for simple limits concludes. For the renewal example, a stationary renewal process with interarrival law nU has, by the equilibrium forward-recurrence formula, P(N_{n,1}((0,a]) >= 1) = (nm)^{-1} times the integral from 0 to a of (1 - F(u/n)) du, so n times this probability tends to a/m by dominated convergence since F(0+) = F(0) = 0. Two points in (0, a] require an interarrival time at most a after the first point, so P(N_{n,1}((0,a]) >= 2) <= (a/(nm)) F(a/n), and n times this bound tends to (a/m) F(0+) = 0.

## Depends on

- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Renewal processes](../renewal-processes/renewal-processes.md)

## Proof depends on

- [Renyi's theorem: void probabilities determine simple point processes](renyi-void-probability-theorem.md)
- [Kallenberg's convergence criterion for point processes](kallenberg-point-process-convergence-criterion.md)
- [Elementary renewal theorem](../renewal-processes/elementary-renewal-theorem.md)

## Sources

- B. Grigelionis, On the convergence of sums of random step processes to a Poisson process, Theory of Probability and Its Applications 8 (1963), 177-182, <https://doi.org/10.1137/1108017>.
- D. J. Daley and D. Vere-Jones, An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure, 2nd ed., Springer (2008), Chapter 11, Section 11.2, <https://doi.org/10.1007/978-0-387-49835-5>.
