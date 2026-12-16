# Cox–Durrett shape inclusions for planar Gamma weights

Give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable Gamma passage time of shape $a>0$ and rate $b>0$. Let $T(x,y)$ be the infimum of the sums of the weights along finite lattice walks from $x$ to $y$, with repetitions counted and the empty walk allowed. Let $\mu$ be the deterministic norm whose values on lattice directions are the almost-sure limits of $T(0,nz)/n$ for positive integer $n$.

For $s>0$ define $B(s)=\{x\in\mathbb R^2:T(0,\lfloor x\rfloor)\le s\}$, with coordinatewise floor, and set $B_\mu=\{x\in\mathbb R^2:\mu(x)\le 1\}$. For each $0<\varepsilon<1$, almost surely there is a finite $s_0>0$ such that for every real $s\ge s_0$,

$$
(1-\varepsilon)B_\mu\subseteq s^{-1}B(s)\subseteq (1+\varepsilon)B_\mu.
$$

A scalar multiple of a set here consists of the multiples of all its points by that scalar.

## Depends on

- [Planar Gamma time-constant norm on lattice directions](planar-gamma-lattice-time-constant.md)
- [Gamma Environment](../gamma-environment.md)
- [Passage Time](../passage-time.md)
- [Limit Shape](../limit-shape.md)
- [Lattice Floor](../lattice-floor.md)

## Expansion

- Add pages, each with its source, for the inputs of the proof that no page states:
  - the difference estimate for planar Gamma weights: some constant $\kappa<\infty$ makes $\sup_{z\ne x}T(x,z)/\|x-z\|_1<\kappa$ have positive probability for every lattice point $x$, from the moment hypothesis that the minimum of the squares of four independent copies of a Gamma weight has finite expectation, and a Borel–Cantelli argument (the survey's Lemma 2.20, p. 17, which gives only an idea of the proof and refers to Cox and Durrett, *Some limit theorems for percolation processes with necessary and sufficient conditions*, Annals of Probability 9 (1981), 583–603);
  - the ergodic theorem along a lattice direction, which makes the good vertices $n_k\zeta$ infinite in number with $n_{k+1}/n_k\to1$ (Claim 1 in the survey's proof of Theorem 2.16, p. 17).

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §1.1, (1.1) and the definition of $B(s)$ (p. 4); §2.3, Theorem 2.16 and (2.6)–(2.8) (p. 15), with the proof on pp. 17–19 identifying the shape by the time-constant norm.
