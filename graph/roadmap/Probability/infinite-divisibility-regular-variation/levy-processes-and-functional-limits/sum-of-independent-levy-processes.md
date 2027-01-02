# A sum of independent Lévy processes is a Lévy process

Let $X^1=(X^1_t)_{t\ge0}$ and $X^2=(X^2_t)_{t\ge0}$ be $\mathbb R^d$-valued Lévy processes with characteristic exponents $\Psi_1$ and $\Psi_2$. If $X^1$ and $X^2$ are independent, then $X=X^1+X^2$ is a Lévy process with characteristic exponent

$$
\Psi=\Psi_1+\Psi_2 .
$$

By induction the same holds for a finite family of mutually independent Lévy processes.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Independence of σ-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Characteristic function of a sum of independent random vectors](../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md), which gives $\Psi=\Psi_1+\Psi_2$ directly from the independence of $X^1$ and $X^2$.
- That a law on $\mathbb R^d$ is determined by its characteristic function, which carries the factorization of $\mathbb E[e^{i\langle\xi,X_t-X_s\rangle}\mathbf 1_F]$ over $F=F_1\cap F_2$, with $F_k\in\mathcal F_s^{X^k}$, the natural filtration of $X^k$ through time $s$, to the independence and the law of the increment.

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/abs/1603.00251v2), arXiv:1603.00251v2, course notes of 2016, read 13 December 2026. Lemma 7.2, which states exactly the above for two independent Lévy processes (not read; unverified).
