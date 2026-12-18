# Stochastic cellular automata and their global functions

Fix an integer $d\ge1$ and finite nonempty sets $Q$ and $R$ of states and random symbols. A *stochastic cellular automaton* on $\mathbb Z^d$ consists of finite neighbourhoods
$V=\{v_1,\ldots,v_\rho\}$ and $V'=\{v'_1,\ldots,v'_{\rho'}\}$ in $\mathbb Z^d$ and a local function
$f:Q^\rho\times R^{\rho'}\to Q$. Its *explicit global function*

$$
F:Q^{\mathbb Z^d}\times R^{\mathbb Z^d}\longrightarrow Q^{\mathbb Z^d}
$$

is

$$
F(c,s)_z=f\big((c_{z+v_i})_{1\le i\le\rho},(s_{z+v'_j})_{1\le j\le\rho'}\big).
$$

For a configuration $c$, its *non-deterministic global function* is the reachable-image set

$$
N_F(c)=\{F(c,s):s\in R^{\mathbb Z^d}\},
$$

whereas its *stochastic global function* is the probability measure

$$
S_F(c)=(s\mapsto F(c,s))_*\nu_R,
$$

where $\nu_R$ is the uniform product measure on $R^{\mathbb Z^d}$. Thus $N_F$ records which images are possible and $S_F$ records their probabilities. [Equal stochastic global functions have equal non-deterministic global functions](equal-stochastic-global-functions-imply-equal-nondeterministic-global-functions.md).

The automaton is *correlation-free* when $V'=\{0\}$, so distinct cells read independent random symbols at one step. It is *noisy* when $N_F(c)=Q^{\mathbb Z^d}$ for every $c$, and it is *white noise* when $S_F(c)=\nu_Q$ for every $c$. It is deterministic when $f$ is independent of its random-symbol argument. Successive steps use independent random configurations; for example,
$F^2(c,s_1,s_2)=F(F(c,s_1),s_2)$.

## Depends on

- [Cellular automata on $\mathbb Z^d$](cellular-automata-on-z-d.md)

## Sources

- P. Arrighi, N. Schabanel and G. Theyssier, "Stochastic Cellular Automata: Correlations, Decidability and Simulations", *Fundamenta Informaticae* 126(2–3):121–156, 2013, doi:[10.3233/FI-2013-875](https://doi.org/10.3233/FI-2013-875); read as arXiv:1304.7185v2: Definitions 3.1 and 3.2, Sections 3.2–3.3, the paragraph defining noisiness before Proposition 4.6 in Section 4.2, and the parenthetical defining white noise in Theorem 5.7.
