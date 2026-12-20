# Non-deterministic automata with equal stochastic global functions have random alphabets with a common prime factor

Let $F_1$ and $F_2$ be [stochastic cellular automata](stochastic-cellular-automata-and-global-functions.md) with the same finite nonempty state set and finite nonempty random-symbol sets $R_1$ and $R_2$. Assume neither automaton is deterministic. If their stochastic global functions are equal, then

$$
\operatorname{PrimeDiv}(|R_1|)\cap\operatorname{PrimeDiv}(|R_2|)\ne\varnothing,
$$

where $\operatorname{PrimeDiv}(n)$ is the set of prime divisors of $n$. Both automata are assumed non-deterministic. The lemma gives this necessary condition for equality of stochastic global functions and makes no claim about equality of their non-deterministic global functions.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)

## Proof depends on

- A cylinder event whose probability is strictly between zero and one: after reducing that rational probability, every prime divisor of its denominator divides both $|R_1|$ and $|R_2|$.

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Lemma 8.1 and its proof.
