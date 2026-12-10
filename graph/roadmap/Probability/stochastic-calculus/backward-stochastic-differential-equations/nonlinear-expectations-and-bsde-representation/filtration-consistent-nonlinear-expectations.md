# Filtration-consistent nonlinear expectations

Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration $(\mathcal{F}_t)_{0 \le t \le T}$. A *nonlinear expectation* is a functional $\mathcal{E} : L^2(\Omega, \mathcal{F}_T, P) \to \mathbb{R}$ that is

1. *strictly monotone*: if $X_1 \ge X_2$ almost surely then $\mathcal{E}[X_1] \ge \mathcal{E}[X_2]$, and in that case $\mathcal{E}[X_1] = \mathcal{E}[X_2]$ only if $X_1 = X_2$ almost surely;
2. *constant preserving*: $\mathcal{E}[c] = c$ for every constant $c$.

It is *$\mathcal{F}$-consistent*, an *$\mathcal{F}$-expectation*, if for every $X \in L^2(\Omega, \mathcal{F}_T, P)$ and every $t \in [0, T]$ there is $\eta \in L^2(\Omega, \mathcal{F}_t, P)$ with

$$
\mathcal{E}[X \mathbf{1}_A] = \mathcal{E}[\eta \mathbf{1}_A] \quad \text{for all } A \in \mathcal{F}_t .
$$

Such an $\eta$ is unique up to almost sure equality: if $\eta_1, \eta_2 \in L^2(\Omega, \mathcal{F}_t, P)$ satisfy $\mathcal{E}[\eta_1 \mathbf{1}_A] = \mathcal{E}[\eta_2 \mathbf{1}_A]$ for all $A \in \mathcal{F}_t$, then taking $A = \{\eta_1 \ge \eta_2\}$ gives $\eta_1 \mathbf{1}_A \ge \eta_2 \mathbf{1}_A$ with equal values of $\mathcal{E}$, so $\eta_1 \mathbf{1}_A = \eta_2 \mathbf{1}_A$ by strict monotonicity, hence $\eta_2 \ge \eta_1$ almost surely; by symmetry $\eta_1 = \eta_2$ almost surely. It is written $\mathcal{E}[X \mid \mathcal{F}_t]$, the *conditional $\mathcal{F}$-expectation* of $X$ given $\mathcal{F}_t$. A process $(X_t)_{t \in [0, T]}$, progressive with $E \int_0^T X_t^2 \, dt < \infty$, is an *$\mathcal{E}$-martingale* if $X_s = \mathcal{E}[X_t \mid \mathcal{F}_s]$ for all $0 \le s \le t \le T$.

## Depends on

- The definitions use only the notions introduced on this page.

## Proof depends on

- The only claim, uniqueness of the conditional $\mathcal{F}$-expectation, is proved on this page from strict monotonicity (Lemma 3.1 of the source).

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 3, Definitions 3.1 and 3.2 and Lemma 3.1 with its proof, and Section 5, Definition 5.1.
