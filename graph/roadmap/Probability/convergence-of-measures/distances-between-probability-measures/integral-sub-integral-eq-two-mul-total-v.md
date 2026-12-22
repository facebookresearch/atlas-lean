# A Hahn set gives a test function attaining twice the total variation

Let $\mu$ and $\nu$
be probability measures on a measurable space $\Omega$ and let $s \subseteq \Omega$ be a Hahn set
of $(\mu, \nu)$: $s$ is measurable, $\mu(B) \le \nu(B)$ for measurable $B \subseteq s$ and
$\nu(B) \le \mu(B)$ for measurable $B \subseteq \Omega \setminus s$. The test function
$g = 1 - 2 \cdot \mathbf{1}_s$, equal to $-1$ on $s$ and to $1$ off $s$, satisfies

$$
\int g \, d\mu - \int g \, d\nu = 2 \sup_B |\mu(B) - \nu(B)|,
$$

the supremum over measurable sets $B \subseteq \Omega$.

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Proposition 4.5, for probability distributions on a finite set; derived here for probability measures on a measurable space.
