# Entanglement monotones, LOCC monotonicity and asymptotic continuity

An entanglement monotone in Vidal's sense does not increase on average under local instruments within LOCC and does not increase when information about measurement outcomes is lost; a monotone may further be normalized and asymptotically continuous.

Let $E$ be a family of functions assigning a real number $E(\rho_{AB}) \ge 0$ to every density operator $\rho_{AB}$ on finite-dimensional bipartite Hilbert spaces $\mathcal{H}_A \otimes \mathcal{H}_B$ ($d_A, d_B \ge 1$).

**(1) Entanglement monotones.** (Vidal 2000, Section II.B) Call $E$ an *entanglement monotone* if it satisfies:

- (C1) for every local instrument $\{\mathcal{M}_k\}$ applied by either party, with outcome states $\sigma_k = \mathcal{M}_k(\rho)/p_k$ of probability $p_k = \operatorname{Tr}(\mathcal{M}_k(\rho)) > 0$,

$$
\sum_{k : p_k > 0} p_k\, E(\sigma_k) \le E(\rho);
$$

- (C2) convexity: $E\bigl(\sum_k p_k \sigma_k\bigr) \le \sum_k p_k E(\sigma_k)$ for every finite ensemble $\{(p_k, \sigma_k)\}$, so forgetting which outcome occurred does not increase $E$.

Horodecki et al. (2009, Section XV) also require $E(\rho) = 0$ for every separable state $\rho$.

**(2) Normalization and asymptotic continuity.** Call $E$ *normalized* if $E(|\Phi_d\rangle\langle\Phi_d|) = \log_2 d$ for every $d \ge 1$, and *asymptotically continuous* if for all sequences of states $\rho_n, \sigma_n$ on spaces of dimension $d_n = d_{A,n} d_{B,n} \ge 2$ with $\frac{1}{2}\|\rho_n - \sigma_n\|_1 \to 0$,

$$
\lim_{n \to \infty} \frac{\bigl|E(\rho_n) - E(\sigma_n)\bigr|}{\log_2 d_n} = 0.
$$

Every entanglement monotone is nonincreasing under LOCC channels (Vidal 2000, Section II.B): by (C1) and (C2), $E(\sum_k p_k \sigma_k) \le \sum_k p_k E(\sigma_k) \le E(\rho)$ for each local step, and induction over the rounds gives $E(\Lambda(\rho)) \le E(\rho)$; in particular $E$ is invariant under local unitaries $U_A \otimes U_B$.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- G. Vidal, *Entanglement monotones*, J. Mod. Opt. 47 (2000), 355–376, Section 2. <https://doi.org/10.1080/09500340008244048>
- R. Horodecki, P. Horodecki, M. Horodecki and K. Horodecki, *Quantum entanglement*, Rev. Mod. Phys. 81 (2009), 865–942, Section XV. <https://doi.org/10.1103/RevModPhys.81.865>
