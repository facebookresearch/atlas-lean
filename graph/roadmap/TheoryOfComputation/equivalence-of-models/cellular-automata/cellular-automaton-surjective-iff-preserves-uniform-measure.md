# Surjectivity is equivalent to preserving the uniform configuration measure

Let $d\ge1$, let $Q$ be a finite nonempty state set, and let $F:Q^{\mathbb Z^d}\to Q^{\mathbb Z^d}$ be a deterministic [cellular automaton](cellular-automata-on-z-d.md). Write $\nu_Q$ for the uniform product measure on $Q^{\mathbb Z^d}$. Then

$$
F\text{ is surjective}\quad\Longleftrightarrow\quad F_*\nu_Q=\nu_Q.
$$

Here $(F_*\nu_Q)(B)=\nu_Q(F^{-1}(B))$ for every Borel set $B$; equivalently, equality can be checked on finite cylinder events. The statement holds in every dimension, not only for one-dimensional shifts.

## Depends on

- [Cellular automata on $\mathbb Z^d$](cellular-automata-on-z-d.md)

## Proof depends on

- The all-dimensional uniform-measure characterization stated in the proof of Theorem 4.1 of the cited source.

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: proof of Theorem 4.1, which states the equivalence in every dimension and cites G. A. Hedlund, *Mathematical Systems Theory* 3 (1969), 320–375 for dimension one, A. Maruoka and M. Kimura, *Information and Control* 32 (1976), 158–162 for higher dimensions, and M. Pivato, "Ergodic Theory of Cellular Automata", 2009 for a modern exposition.
