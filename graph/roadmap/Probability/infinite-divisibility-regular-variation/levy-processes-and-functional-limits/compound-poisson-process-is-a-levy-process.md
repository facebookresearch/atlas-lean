# A compound Poisson process is a Lévy process

Let $(N_t)_{t\ge0}$ be a Poisson process of rate $\lambda>0$ almost every path of which is right-continuous, and let $H_1,H_2,\dots$ be independent $\mathbb R^d$-valued random variables with common law $\mu$, independent of $N$. The **compound Poisson process** with rate $\lambda$ and jump law $\mu$ is

$$
C_t=H_1+\dots+H_{N_t},\qquad C_0=0 .
$$

Then $(C_t)_{t\ge0}$ is an $\mathbb R^d$-valued Lévy process with characteristic exponent

$$
\Psi(\xi)=\lambda\int_{y\ne0}\bigl(1-e^{i\langle\xi,y\rangle}\bigr)\,\mu(dy),\qquad \xi\in\mathbb R^d,
$$

and $(N_t)_{t\ge0}$, being right-continuous by hypothesis, is itself such a process, the case $d=1$ and $\mu=\delta_1$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of σ-fields](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)

## Proof depends on

- The conditioning on the increments of $N$: for $F$ in the past of $s$,
  $\mathbb E\bigl[e^{i\langle\xi,C_t-C_s\rangle}\mathbf 1_F\bigr]=\sum_{n\ge0}\mathbb P(N_t-N_s=n)\,\widehat\mu(\xi)^n\,\mathbb P(F)$, where $\widehat\mu(\xi)=\int e^{i\langle\xi,y\rangle}\mu(dy)$ and the $n$-th power is the characteristic function of a sum of $n$ independent jumps, the independence being the one listed under `## Depends on`.

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), course notes of 2016, read 13 December 2026. Theorem 3.4, for the Poisson process of Example 3.2.c) built from its jump times (hence with right-continuous paths), with exponent (3.4), proved by Campbell's formula, Lemma 3.3, (3.3). This page takes its Poisson process from the increments definition it links, with right-continuous paths assumed, so the conditioning argument under `## Proof depends on` is what proves the statement under this page's hypothesis.
