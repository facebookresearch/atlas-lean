# Efron's biased coin design

Efron's biased coin design favours whichever treatment is currently behind, which keeps the treatment imbalance bounded in probability while retaining randomness of every allocation.

**Theorem (Efron's biased coin).** Fix $p \in (\tfrac12, 1)$. Patients $1, 2, \dots$ are assigned sequentially to treatments $A$ or $B$; let $D_n$ be the number assigned to $A$ minus the number assigned to $B$ after $n$ patients, $D_0 = 0$. Patient $n+1$ receives $A$ with probability $\tfrac12$ if $D_n = 0$, with probability $p$ if $D_n < 0$ and with probability $1 - p$ if $D_n > 0$. Then $(|D_n|)_{n \ge 0}$ is an irreducible Markov chain on $\{0, 1, 2, \dots\}$ whose even and odd sub-chains are positive recurrent, with limiting distributions along even times

$$
\lim_{n \to \infty} \mathbb{P}(|D_{2n}| = 0) = 1 - \frac{q}{p}, \qquad \lim_{n \to \infty} \mathbb{P}(|D_{2n}| = 2j) = \Bigl(1 - \frac{q^2}{p^2}\Bigr)\Bigl(\frac{q}{p}\Bigr)^{2j-1}, \ j \ge 1,
$$

with $q = 1 - p$. In particular $D_n = O_P(1)$ and the proportion of patients on $A$ satisfies $n^{-1}N_A(n) - \tfrac12 = O_P(n^{-1})$, whereas complete randomization ($p = \tfrac12$) has $D_n$ of order $\sqrt n$.

## Depends on

- [Doubly adaptive biased coin design](../response-adaptive-randomization/doubly-adaptive-biased-coin-design.md)
- [Markov chain with respect to a filtration](../../../markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Recurrence of a Markov kernel](../../../markov-chains/foster-lyapunov-criteria/is-recurrent.md)
- [Tightness on the real line](../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [Doubly adaptive biased coin design](../response-adaptive-randomization/doubly-adaptive-biased-coin-design.md)
- [Sharp imbalance bounds for a balancing coin](sharp-imbalance-bounds-for-a-balancing-coin.md) with tie probability $t=1/2$.
- [Parity laws of a reflected biased walk](parity-laws-of-a-reflected-biased-walk.md) starting at zero.
- [De Moivre–Laplace limit theorem](../../../central-limit-theorems/de-moivre-laplace-theorem/de-moivre-laplace-tendsto-in-distributio.md) for complete randomization.

## Sources

- B. Efron, "Forcing a sequential experiment to be balanced", *Biometrika*, 1971, Sections 2 and 3, <https://doi.org/10.1093/biomet/58.3.403>.
- R. Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), version 5 of January 11, 2019, Example 5.5.4, p. 301, Theorem 5.5.12, pp. 306–307, Theorem 5.6.6, pp. 313–314, and Lemma 5.7.1, p. 317, for the general birth–death balance, positive recurrence, aperiodic convergence and cyclic class results only.
