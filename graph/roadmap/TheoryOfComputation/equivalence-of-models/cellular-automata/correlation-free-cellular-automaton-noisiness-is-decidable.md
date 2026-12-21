# Noisiness of correlation-free cellular automata is decidable

Let $F$ be a correlation-free [stochastic cellular automaton](stochastic-cellular-automata-and-global-functions.md), so each cell reads only its own independent random symbol. It is decidable whether $F$ is noisy. More precisely, if
$f:Q^\rho\times R\to Q$ is its local function, then $F$ is noisy if and only if

$$
\forall u\in Q^\rho\;\forall q\in Q\;\exists r\in R,\quad f(u,r)=q.
$$

All sets in this condition are finite, so it gives a finite decision procedure. The criterion holds in every fixed dimension; the geometry enters only through the finite state neighbourhood represented by $u$.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Theorem 5.6 and its proof.
