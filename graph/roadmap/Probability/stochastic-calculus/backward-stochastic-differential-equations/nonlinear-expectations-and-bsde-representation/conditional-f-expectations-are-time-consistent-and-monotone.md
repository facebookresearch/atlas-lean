# Conditional F-expectations are time-consistent and monotone

Let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) on $L^2(\Omega, \mathcal{F}_T, P)$ with conditional expectations $\mathcal{E}[X \mid \mathcal{F}_t]$, characterized by $\mathcal{E}[X \mathbf{1}_A]$ $= \mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A]$ for all $A \in \mathcal{F}_t$.

**Theorem.** For all $X, \zeta \in L^2(\Omega, \mathcal{F}_T, P)$ and $0 \le s \le t \le T$:

1. $\mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t] \mid \mathcal{F}_s]$ $= \mathcal{E}[X \mid \mathcal{F}_s]$ almost surely; if $\mathcal{F}_0$ is trivial, $\mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t]] = \mathcal{E}[X]$.
2. $\mathcal{E}[X \mathbf{1}_A \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A$ for every $A \in \mathcal{F}_t$.
3. $$
    \mathcal{E}[X \mathbf{1}_A + \zeta \mathbf{1}_{A^c} \mid \mathcal{F}_t] = \mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A + \mathcal{E}[\zeta \mid \mathcal{F}_t] \mathbf{1}_{A^c}
    $$

    for every $A \in \mathcal{F}_t$.

4. If $X \le \zeta$ almost surely, then $\mathcal{E}[X \mid \mathcal{F}_t]$ $\le \mathcal{E}[\zeta \mid \mathcal{F}_t]$ almost surely; if moreover $\mathcal{E}[X \mid \mathcal{F}_t]$ $= \mathcal{E}[\zeta \mid \mathcal{F}_t]$ almost surely, then $X = \zeta$ almost surely.

*Proof.* Each identity is proved by checking the characterization on every $A$ in the relevant $\sigma$-algebra and applying the uniqueness of conditional $\mathcal{F}$-expectations from the definition page.

1. For $A \in \mathcal{F}_s \subseteq \mathcal{F}_t$,

    $$
    \mathcal{E}[\mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t] \mid \mathcal{F}_s] \mathbf{1}_A] = \mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A] = \mathcal{E}[X \mathbf{1}_A] = \mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_s] \mathbf{1}_A] .
    $$

    With $s = 0$ and $A = \Omega$, and $\mathcal{E}[\cdot \mid \mathcal{F}_0]$ a constant equal to $\mathcal{E}[\cdot]$ (constants are preserved), the second claim follows.

2. For $B \in \mathcal{F}_t$,

    $$
    \mathcal{E}[\mathcal{E}[X \mathbf{1}_A \mid \mathcal{F}_t] \mathbf{1}_B] = \mathcal{E}[X \mathbf{1}_{A \cap B}] = \mathcal{E}[\mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_{A \cap B}] = \mathcal{E}[(\mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A) \mathbf{1}_B] ,
    $$

    and $\mathcal{E}[X \mid \mathcal{F}_t] \mathbf{1}_A$ is $\mathcal{F}_t$-measurable.

3. Split along $A$ and $A^c$ and apply part 2 to each piece: $\mathcal{E}[Y \mid \mathcal{F}_t]$ $= \mathcal{E}[Y \mid \mathcal{F}_t] \mathbf{1}_A$ $+ \mathcal{E}[Y \mid \mathcal{F}_t] \mathbf{1}_{A^c}$ $= \mathcal{E}[Y \mathbf{1}_A \mid \mathcal{F}_t]$ $+ \mathcal{E}[Y \mathbf{1}_{A^c} \mid \mathcal{F}_t]$ for $Y = X \mathbf{1}_A + \zeta \mathbf{1}_{A^c}$, with $Y \mathbf{1}_A = X \mathbf{1}_A$ and $Y \mathbf{1}_{A^c} = \zeta \mathbf{1}_{A^c}$, then part 2 again.
4. Write $X_t = \mathcal{E}[X \mid \mathcal{F}_t]$ and $\zeta_t = \mathcal{E}[\zeta \mid \mathcal{F}_t]$, and let $A = \{X_t > \zeta_t\} \in \mathcal{F}_t$. Monotonicity gives $\mathcal{E}[X_t \mathbf{1}_A] = \mathcal{E}[X \mathbf{1}_A]$ $\le \mathcal{E}[\zeta \mathbf{1}_A]$ $= \mathcal{E}[\zeta_t \mathbf{1}_A]$, while $X_t \mathbf{1}_A \ge \zeta_t \mathbf{1}_A$ with strict monotonicity would give $\mathcal{E}[X_t \mathbf{1}_A] > \mathcal{E}[\zeta_t \mathbf{1}_A]$ if $P(A) > 0$. So $P(A) = 0$. If $X_t = \zeta_t$, then $\mathcal{E}[X] = \mathcal{E}[X_t \mathbf{1}_\Omega]$ $= \mathcal{E}[\zeta_t \mathbf{1}_\Omega] = \mathcal{E}[\zeta]$ and strict monotonicity with $X \le \zeta$ gives $X = \zeta$. $\square$

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations, their conditional expectations and uniqueness.

## Proof depends on

- The uniqueness of conditional $\mathcal{F}$-expectations is proved on the definition page, linked under Depends on; the remaining steps are checked on the page.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 3, Lemmas 3.3–3.6 with their proofs.
