# Almost sure relative compactness of the empirical measures of Dyson Brownian motion

Fix $\beta\ge1$ and $T<\infty$. For each $N\ge2$ let $\lambda^{(N)}$ be [Dyson Brownian motion](dyson-brownian-motion-sde.md) started at $\lambda^{(N)}(0)\in\overline{\Delta_N}$, all defined on one probability space, with empirical measures $L_N(t)$. Assume

$$
C_0=\sup_N\frac1N\sum_{i=1}^N\log\bigl(\lambda_i^{(N)}(0)^2+1\bigr)<\infty.
$$

Then almost surely the sequence of paths $(L_N(t))_{t\in[0,T]}$, $N\ge2$, is relatively compact in $C([0,T],M_1(\mathbb R))$. Here $M_1(\mathbb R)$ is the space of probability measures on $\mathbb R$ with the topology of weak convergence, metrized for instance by the bounded Lipschitz distance, and the path space has the uniform distance.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Proof depends on

- [Itô formula for the empirical measure of Dyson Brownian motion](ito-formula-for-dyson-empirical-measures.md)
- [First Borel–Cantelli lemma for outer measures](../../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Prokhorov's theorem, sequential form on $\mathbb{R}$](../../../../convergence-of-measures/prokhorov-theorem/prokhorov-sequential.md)
- [Arzelà–Ascoli for curves on a compact interval](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/arzela-ascoli-for-curves-on-a-compact-interval.md)

## Expansion

A good expansion first compares the statement with the compactness lemma in the book cited below, and checks whether the book assumes there that $L_N(0)$ converges weakly; the statement above does not assume it. It then states on separate pages: the almost sure uniform bound on $\langle L_N(t),\log(1+x^2)\rangle$ for $t\le T$; the almost sure vanishing of the martingale terms for a countable family of test functions; and the deterministic compactness criterion for paths in $M_1(\mathbb R)$ that these two facts feed.

## Sources

- The main result is derived here.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Lemma 4.3.14 (not read; unverified), for the corresponding step in the proof of Proposition 4.3.10.
