# White noise and noisiness of squares of correlation-free cellular automata are undecidable in dimension at least two

Fix an integer $d\ge2$. For a correlation-free [stochastic cellular automaton](stochastic-cellular-automata-and-global-functions.md) $F$ in dimension $d$, each of the following problems is undecidable:

1. whether $F^2$ is white noise, meaning that $S_{F^2}(c)$ is the uniform product measure on the configuration space for every $c$;
2. whether $F^2$ is noisy, meaning that $N_{F^2}(c)$ is the whole configuration space for every $c$.

The two steps use independent random configurations. In the reduction, a deterministic cellular automaton $H$ on $Q^{\mathbb Z^d}$ is sent to a correlation-free automaton $G$ with state set $Q\times Q$ and random-symbol set $Q$, defined by

$$
G((c,c'),s)=(H(c'),s).
$$

Then $G^2((c,c'),s,s')=(H(s),s')$. Consequently $G^2$ is white noise exactly when $H$ preserves the uniform product measure, and it is noisy exactly when $H$ is surjective.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Surjectivity is equivalent to preserving the uniform configuration measure](cellular-automaton-surjective-iff-preserves-uniform-measure.md)
- [Surjectivity of cellular automata is undecidable in every fixed dimension at least two](cellular-automaton-surjectivity-undecidable-in-dimension-at-least-two.md)

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Theorem 5.7 and its proof.
