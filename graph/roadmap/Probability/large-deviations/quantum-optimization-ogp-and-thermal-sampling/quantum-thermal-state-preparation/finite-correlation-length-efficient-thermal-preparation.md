# Finite correlation length implies efficient preparation of quantum thermal states

If a $D$-dimensional lattice Gibbs state $\rho$ is uniformly $\varepsilon(\ell)$-clustering and uniformly $\delta(\ell)$-Markov, then a depth-$D$ mixed quantum circuit of local channels of range $O(\ell)$ prepares $\rho$ to trace-distance error $c_D L^D (\delta(\ell) + \varepsilon(\ell/2) + \gamma(\ell/2))$.

Let $H$ be a local bounded Hamiltonian on a $D$-dimensional lattice $\Lambda$ of side length $L$ with Gibbs state $\rho = e^{-\beta H} / \operatorname{Tr}(e^{-\beta H})$ at inverse temperature $\beta > 0$, and let $\gamma(\ell) := c_1 e^{-c_2 \ell}$ be the quantum belief-propagation locality bound (Brandão and Kastoryano 2019, Eq. (5)). Assume $(H, \beta)$ satisfies two uniform spatial decay conditions (Brandão and Kastoryano, §2):

1. (Uniform $\varepsilon(\ell)$-clustering) On every subregion $X \subseteq \Lambda$, connected correlations of $\rho_X$ decay as $\varepsilon(\ell)$ at distance $\ell$.
2. (Uniform $\delta(\ell)$-Markov property) For every shielded tripartition $A B C$ with buffer width $\ell$, local recovery maps $\mathcal{R}_{B \to A B}$ reconstruct the Gibbs state with trace-distance error at most $\delta(\ell)$ (controlled via Fawzi–Renner Theorem 2, Eq. (9), by the square root of the conditional mutual information $I_\rho(A : C \mid B)$).

Then (Brandão and Kastoryano 2019, Theorem 5, Eq. (17)) there exists a quantum channel $\mathcal{F}$ implemented as a depth-$D$ mixed quantum circuit composed of local channels of range $O(\ell)$ such that for any initial state $\psi$,

$$
\bigl\|\mathcal{F}(\psi) - \rho\bigr\|_1 \le c_D L^D \bigl(\delta(\ell) + \varepsilon(\ell / 2) + \gamma(\ell / 2)\bigr),
$$

where $c_D > 0$ depends only on the lattice dimension $D$ and interaction parameters. In particular, when $\varepsilon(\ell)$ and $\delta(\ell)$ decay exponentially in $\ell$, choosing $\ell = O(\log(L^D / \eta))$ prepares $\rho$ to trace-distance error $\eta$ with circuit depth $D$ and local channels acting on $O(\log^D(L^D / \eta))$ sites.

## Depends on

- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Proof depends on

- [Quantum Gibbs-state clustering of correlations and Markov property](quantum-gibbs-state-clustering-and-markov-property.md)

## Expansion

Decompose into: (a) local indistinguishability of reduced Gibbs states under uniform $\varepsilon(\ell)$-clustering via quantum belief propagation (Brandão–Kastoryano, Theorem 4); (b) local Petz-map recovery from small conditional mutual information via Fawzi–Renner (Theorem 2, Eqs. (8)–(9)); and (c) the $D$-stage overlapping block-tiling construction producing the depth-$D$ channel circuit $\mathcal{F}$ with error bound Eq. (17) (Theorem 5).

## Sources

- F. G. S. L. Brandão and M. J. Kastoryano, *Finite correlation length implies efficient preparation of quantum thermal states*, Communications in Mathematical Physics 365(1) (2019), 1–16, Theorems 2, 4, and 5 (Eq. (17)), [DOI:10.1007/s00220-018-3150-8](https://doi.org/10.1007/s00220-018-3150-8), [arXiv:1609.07877](https://arxiv.org/abs/1609.07877).
