# Expectations of bounded test functions differ by at most twice the total variation

Let $\mu$ and $\nu$ be probability measures on a measurable space $\Omega$ and let
$g : \Omega \to \mathbb{R}$ be measurable with $|g(\omega)| \le 1$ for every $\omega$. Then

$$
\int g \, d\mu - \int g \, d\nu \le 2 \sup_B |\mu(B) - \nu(B)|,
$$

the supremum over measurable sets $B \subseteq \Omega$.

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Proposition 4.5, for probability distributions on a finite set; derived here for probability measures on a measurable space, through a Hahn decomposition.
