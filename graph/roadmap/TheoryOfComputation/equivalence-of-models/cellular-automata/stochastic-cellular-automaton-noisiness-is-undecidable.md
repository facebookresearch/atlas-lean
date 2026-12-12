# Noisiness of stochastic cellular automata is undecidable in dimension at least two

Fix an integer $d\ge2$. There is no algorithm that decides whether a given [stochastic cellular automaton](stochastic-cellular-automata-and-global-functions.md) on $Q^{\mathbb Z^d}$ is noisy, meaning that

$$
N_F(c)=Q^{\mathbb Z^d}
$$

for every configuration $c$. The input is the finite state set, finite random-symbol set, two finite neighbourhoods and local function of the automaton.

The reduction sends a deterministic cellular automaton $F$ to the stochastic automaton $G(c,s)=F(s)$. Then $G$ is noisy exactly when $F$ is surjective.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Surjectivity of cellular automata is undecidable in every fixed dimension at least two](cellular-automaton-surjectivity-undecidable-in-dimension-at-least-two.md)
- The construction in [Equality of non-deterministic and stochastic global functions is undecidable in dimension at least two](equality-of-nondeterministic-and-stochastic-global-functions-is-undecidable.md)

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Proposition 4.6 and its proof.
