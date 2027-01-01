# Adaptedness and path regularity of an Itô process

Let $X$ be given by an [Itô representation](ito-representation.md) on a filtered probability space, with initial value $\xi$, drift coefficient $b$, diffusion coefficient $\sigma$ and real Brownian motion $B$:

$$
X_t=\xi+A_t+\int_0^t\sigma_s\,dB_s,\qquad A_t=\int_0^t b_s\,ds.
$$

Both $A$ and $X$ are adapted to the given filtration and almost surely have continuous paths. Almost surely, on every finite interval $[0,T]$ the total variation of the drift path is

$$
\operatorname{Var}_{[0,T]}(A)=\int_0^T |b_s|\,ds<\infty.
$$

## Depends on

- [An Itô representation driven by a real Brownian motion](ito-representation.md)
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Adaptedness of the time integral](../ordinary-integrals-of-progressive-processes/adapted-time-integral.md): applied to $b$, without assuming its paths are continuous.
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md): the continuous adapted stochastic term.

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, November 14, 2016, §1.2, properties (B)–(C) on p. 6, §1.5, Proposition 7, and §2.2, pp. 12–13 (measurability and continuous version).
- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), University of Bonn, November 1, 2019, §6.1, pp. 104–105, properties 1–2 of Lebesgue–Stieltjes integrals (variation and continuous part, with integrator $s\mapsto s$).
