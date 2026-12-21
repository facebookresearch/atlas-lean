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

- Prove that if $t_1,\dots,t_4$ are independent Gamma variables of shape $a>0$ and rate $b>0$, then $\mathbb E\min\{t_1^2,\dots,t_4^2\}<\infty$ (not covered in Auffinger, Damron and Hanson, 2015, Section 2.3, (2.6) and Theorem 2.16, p. 15).
- Prove that the Gamma law of shape $a>0$ and rate $b>0$ gives the point $0$ probability less than the bond percolation threshold $p_c(2)$ of $\mathbb Z^2$ (not covered in Auffinger, Damron and Hanson, 2015, Section 2.3, (2.7) and Theorem 2.16, p. 15).
- Prove that for the planar Gamma weights there is a constant $\kappa<\infty$ such that $P\bigl(\sup_{z\in\mathbb Z^2,z\ne x}T(x,z)/\|x-z\|_1<\kappa\bigr)>0$ for every $x\in\mathbb Z^2$ (stated without proof in Auffinger, Damron and Hanson, 2015, Section 2.3, Lemma 2.20, p. 17).
- Define a lattice point $x$ to be good when $\sup_{z\ne x}T(x,z)/\|x-z\|_1<\kappa$, and, for $\zeta\in\mathbb Z^2\setminus\{0\}$, $(n_k)$ the increasing sequence of positive integers $n$ with $n\zeta$ good (Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, p. 17).
- Prove that for each $\zeta\in\mathbb Z^2\setminus\{0\}$, almost surely $(n_k)$ is infinite and $n_{k+1}/n_k\to1$ (Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, Claim 1 and its proof, pp. 17–18).
- Prove that almost surely $T(0,nx)/n\to\mu(x)$ for every $x\in\mathbb Z^2$ (stated without proof in Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, p. 18).
- Prove that if $\mu$ is not identically zero, then $\mu$ is a norm on $\mathbb R^2$ and there are constants $0<c_L\le c_U$ with $c_L\|x\|_1\le\mu(x)\le c_U\|x\|_1$ for all $x\in\mathbb R^2$ (stated without proof in Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, Term 4, p. 19).
- Prove that if $T(0,nx)/n\to\mu(x)$ for every $x\in\mathbb Z^2$ and, for every $\zeta\in\mathbb Z^2\setminus\{0\}$, $(n_k)$ is infinite with $n_{k+1}/n_k\to1$, then for every sequence $x_n\in\mathbb Z^2$ with $\|x_n\|_1\to\infty$ and $x_n/\|x_n\|_1\to y$, $T(0,x_n)/\|x_n\|_1\to\mu(y)$ (stated without proof in Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, Terms 1 to 4, pp. 18 to 19).
- Prove that almost surely, for every $\delta>0$, only finitely many $x\in\mathbb Z^2$ satisfy $|T(0,x)-\mu(x)|>\delta\|x\|_1$ (Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, pp. 18–19).
- Prove that if $\mu$ is not identically zero and almost surely, for every $\delta>0$, only finitely many $x\in\mathbb Z^2$ satisfy $|T(0,x)-\mu(x)|>\delta\|x\|_1$, then for each $0<\varepsilon<1$ almost surely there is $s_0$ with $(1-\varepsilon)B_\mu\subseteq s^{-1}B(s)\subseteq(1+\varepsilon)B_\mu$ for all $s\ge s_0$ (stated without proof in Auffinger, Damron and Hanson, 2015, Section 2.3, proof of Theorem 2.16, p. 18).

- Add pages, each with its source, for the inputs of the proof that no page states:
  - the difference estimate for planar Gamma weights: some constant $\kappa<\infty$ makes $\sup_{z\ne x}T(x,z)/\|x-z\|_1<\kappa$ have positive probability for every lattice point $x$, from the moment hypothesis that the minimum of the squares of four independent copies of a Gamma weight has finite expectation, and a Borel–Cantelli argument (the survey's Lemma 2.20, p. 17, which gives only an idea of the proof and refers to Cox and Durrett, *Some limit theorems for percolation processes with necessary and sufficient conditions*, Annals of Probability 9 (1981), 583–603);

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §1.1, (1.1) and the definition of $B(s)$ (p. 4); §2.3, Theorem 2.16 and (2.6)–(2.8) (p. 15), with the proof on pp. 17–19 identifying the shape by the time-constant norm.
