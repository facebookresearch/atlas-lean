# Coordinates of a product of probability spaces are independent

Let $\iota$ be an arbitrary index set and, for each $i \in \iota$, let $P_i$ be a probability measure on a measurable
space $\Omega_i$ and $X_i : \Omega_i \to \mathcal X_i$ a measurable map into a measurable space $\mathcal X_i$. Let
$\bigotimes_{i \in \iota} P_i$ be the product measure on $\prod_{i \in \iota} \Omega_i$ with the product σ-algebra: the
probability measure under which, for every finite set $J \subseteq \iota$, the coordinates in $J$ have the joint law
$\bigotimes_{j \in J} P_j$. Then the maps $\omega \mapsto X_i(\omega_i)$, $i \in \iota$, are mutually independent under
$\bigotimes_{i \in \iota} P_i$.

## Sources

- [Mathlib, `ProbabilityTheory.iIndepFun_infinitePi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/InfinitePi.lean#L122-L130).
