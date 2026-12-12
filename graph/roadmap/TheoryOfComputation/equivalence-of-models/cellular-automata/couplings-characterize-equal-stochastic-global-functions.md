# Couplings characterize equality of stochastic global functions

Let $F_1$ and $F_2$ be [stochastic cellular automata](stochastic-cellular-automata-and-global-functions.md) in the same dimension with the same finite nonempty state set $Q$, but possibly different finite nonempty random-symbol sets $R_1$ and $R_2$, neighbourhoods and local functions. Their stochastic global functions are equal if and only if, for every configuration $c\in Q^{\mathbb Z^d}$, there is a probability measure $\gamma_c$ on
$R_1^{\mathbb Z^d}\times R_2^{\mathbb Z^d}$ such that

1. the marginals of $\gamma_c$ are the uniform product measures $\nu_{R_1}$ and $\nu_{R_2}$; and
2. $\gamma_c\{(s_1,s_2):F_1(c,s_1)=F_2(c,s_2)\}=1$.

The coupling may depend on $c$. This characterizes equality of the measure-valued stochastic global functions; it does not characterize equality of the set-valued non-deterministic global functions.

## Depends on

- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)

## Proof depends on

- Consistent couplings on finite cylinders and compactness of the space of probability measures, as in the source's proof.

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Definitions 4.3 and 4.4 and Theorem 4.5 with its proof.
