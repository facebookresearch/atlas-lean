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

- [Characteristic function of a sum of independent random vectors](../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md), applied by induction, which gives $\widehat\mu(\xi)^n$ as the characteristic function of $H_1+\dots+H_n$, the $H_k$ being independent and identically distributed. The conditioning on the increments of $N$ then gives, for $F\in\sigma(C_r:r\le s)$,
  $\mathbb E\bigl[e^{i\langle\xi,C_t-C_s\rangle}\mathbf 1_F\bigr]=\sum_{n\ge0}\mathbb P(N_t-N_s=n)\,\widehat\mu(\xi)^n\,\mathbb P(F)$, where $\widehat\mu(\xi)=\int e^{i\langle\xi,y\rangle}\mu(dy)$.
- That a law on $\mathbb R^d$ is determined by its characteristic function, which carries the factorization to the independence and the law of the increment. No page states this; the Lévy inversion formula on main is one-dimensional.

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), course notes of 2016, read 13 December 2026. Theorem 3.4, for the Poisson process of Example 3.2.c) built from its jump times, with exponent (3.4), proved by Campbell's formula, Lemma 3.3, (3.3).
- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018, read in the authors' freely available text, §7.1, Theorem 7.2, the interval theorem: a point process on $[0,\infty)$ is a homogeneous Poisson process of rate $\gamma$ if and only if its inter-arrival times $T_n-T_{n-1}$ are independent and exponentially distributed with parameter $\gamma$. This is the step that carries a process satisfying the increments definition this page links, with right-continuous paths, to the jump-time construction of Example 3.2.c), so that Theorem 3.4 applies to it.
