# Pathwise compactness of the empirical Dyson measures

Put the drift-free $N$-particle Dyson motions with a fixed $\beta\ge1$ on one probability space. Write $L_N(t)$ for their empirical measures. Suppose the deterministic $L_N(0)$ converge weakly to a probability measure, and that the initial logarithmic moments satisfy

$$
\sup_{N\ge2}\int\log(1+x^2)\,L_N(0,dx)<\infty.
$$

Then for each fixed $T<\infty$, on an event of probability one the paths $(L_N(t))_{0\le t\le T}$ form a relatively compact family in $C([0,T],\mathcal P(\mathbb R))$, with the uniform topology induced by a metric for weak convergence. There is no square-moment assumption and no independence assumption between different particle counts.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Proof depends on

- [Test-function identity for the empirical Dyson measure](dyson-empirical-test-function-identity.md)
- [First Borel–Cantelli lemma for outer measures](../../../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Prokhorov's theorem, sequential form on $\mathbb R$](../../../convergence-of-measures/prokhorov-theorem/prokhorov-sequential.md)

## Proof sketch

Use $f(x)=\log(1+x^2)$ in the test-function identity. Both derivatives are bounded, so the diagonal correction and the divided-difference drift have uniformly bounded integrands. The martingale supremum tends to zero almost surely by its summable $N^{-2}$ second-moment bound, Markov's inequality and Borel–Cantelli. Consequently the logarithmic moments of $L_N(t)$, uniformly over $N$ and $t\le T$, are bounded by a finite random constant. Since $f(x)\to\infty$ as $|x|\to\infty$, this gives uniform tightness of the entire range of measures.

Next apply the identity to a countable measure-determining family of smooth compactly supported test functions, for example a family dense in the space of continuous functions vanishing at infinity. Work on the event on which the martingale suprema for every test function tend to zero. The integral drifts for each fixed test are uniformly Lipschitz in time. For a given tolerance the martingale suprema are uniformly small beyond some index; use continuity for the finitely many paths at smaller indices. This gives equicontinuity of the integrals of each test function. On the weakly compact closure of the range from the first step, the countable family of integrals determines the weak topology. Coordinate equicontinuity and Arzelà–Ascoli then give relative compactness of the measure-valued paths themselves, not just tightness at each fixed time.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, [*An Introduction to Random Matrices*](https://doi.org/10.1017/CBO9780511801334), Cambridge University Press (2010), §4.3, Lemmas 4.3.13–4.3.14 ([authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf)), under the logarithmic hypothesis of Proposition 4.3.10 as restated in [Andraus–Katori, Theorem I.1](https://arxiv.org/abs/1602.00449v1).
- S. Li, X.-D. Li, and Y.-X. Xie, [*Generalized Dyson Brownian motion, McKean–Vlasov equation and eigenvalues of random matrices*](https://arxiv.org/abs/1303.1240v1), §3.1.1, equation (27) and the test-function compactness argument. Here the external drift is absent, and summability of the martingale estimates gives the pathwise version.
