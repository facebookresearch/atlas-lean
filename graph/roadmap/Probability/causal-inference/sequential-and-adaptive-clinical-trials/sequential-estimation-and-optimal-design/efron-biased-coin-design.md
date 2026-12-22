# Efron's biased coin design

Efron's biased coin design favours whichever treatment is currently behind, which keeps the treatment imbalance bounded in probability while retaining randomness of every allocation.

**Theorem (Efron's biased coin).** Fix $p \in (\tfrac12, 1)$. Patients $1, 2, \dots$ are assigned sequentially to treatments $A$ or $B$; let $D_n$ be the number assigned to $A$ minus the number assigned to $B$ after $n$ patients, $D_0 = 0$. Patient $n+1$ receives $A$ with probability $\tfrac12$ if $D_n = 0$, with probability $p$ if $D_n < 0$ and with probability $1 - p$ if $D_n > 0$. Then $(|D_n|)_{n \ge 0}$ is an irreducible Markov chain on $\{0, 1, 2, \dots\}$ whose even and odd sub-chains are positive recurrent, with limiting distributions along even times

$$
\lim_{n \to \infty} \mathbb{P}(|D_{2n}| = 0) = 1 - \frac{q}{p}, \qquad \lim_{n \to \infty} \mathbb{P}(|D_{2n}| = 2j) = \Bigl(1 - \frac{q^2}{p^2}\Bigr)\Bigl(\frac{q}{p}\Bigr)^{2j-1}, \ j \ge 1,
$$

with $q = 1 - p$. In particular $D_n = O_P(1)$ and the proportion of patients on $A$ satisfies $n^{-1}N_A(n) - \tfrac12 = O_P(n^{-1})$, whereas complete randomization ($p = \tfrac12$) has $D_n$ of order $\sqrt n$.

## Expansion

The node needs: the Markov property of $D_n$ and of $|D_n|$ with transition probabilities $p$ toward zero and $q$ away from it (except at $0$); periodicity two of the chain, handled by passing to even and odd times; positive recurrence of the reflected random walk with drift toward the origin; computation of its stationary law by detailed balance, giving a geometric distribution with ratio $(q/p)^2$ on the even states; and the implications for imbalance and allocation proportion.

## Depends on

- [Doubly adaptive biased coin design](../response-adaptive-randomization/doubly-adaptive-biased-coin-design.md)

## Proof depends on

- [Doubly adaptive biased coin design](../response-adaptive-randomization/doubly-adaptive-biased-coin-design.md)

## Sources

- B. Efron, "Forcing a sequential experiment to be balanced", *Biometrika*, 1971, Sections 2 and 3, <https://doi.org/10.1093/biomet/58.3.403>.
