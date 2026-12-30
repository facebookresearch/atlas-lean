# Independent random variables with prescribed laws

Let $I$ be an arbitrary index set. For each $i \in I$, let $E_i$ be a measurable space and let $\mu_i$ be a
probability measure on $E_i$. There exist a probability space $(\Omega, P)$ and measurable maps
$X_i : \Omega \to E_i$ such that the family $(X_i)_{i \in I}$ is mutually independent under $P$ and each $X_i$
has law $\mu_i$: for every measurable set $A \subseteq E_i$,

$$P(X_i \in A) = \mu_i(A).$$

The index set may be empty, in which case only the existence of a probability space is required.

## Sources

- [Mathlib, `ProbabilityTheory.exists_hasLaw_indepFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLawExists.lean#L34-L46).
