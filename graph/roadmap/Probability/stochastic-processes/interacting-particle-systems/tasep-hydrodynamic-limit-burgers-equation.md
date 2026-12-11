# Hydrodynamic limit of ASEP and TASEP to the inviscid Burgers equation

Fix $p,q\ge0$ with $p+q=1$ and $p\ne q$; the case $p=1$ is TASEP. Let $\mathcal L$ be the generator of the [one-dimensional simple exclusion process](asymmetric-simple-exclusion-process-definition.md) with these jump probabilities. For each positive integer $N$ let $(\eta^N_t)_{t\ge0}$ be the Markov process on $\{0,1\}^{\mathbb Z}$ with generator $N\mathcal L$ and initial distribution $\mu^N$, and write $\mathbb P^N$ for its law.

Let $\rho_0\in L^\infty(\mathbb R)$. Suppose that each $\mu^N$ is a product measure, and that the numbers $\rho_{u,N}=\mu^N(\eta(u)=1)$, $u\in\mathbb Z$, satisfy

$$
\lim_{N\to\infty}\int_{|x|\le k}\bigl|\rho_{[xN],N}-\rho_0(x)\bigr|\,dx=0\qquad\text{for every }k>0,
$$

where $[xN]$ is the integer part of $xN$. Then for every $t>0$, every smooth compactly supported $J:\mathbb R\to\mathbb R$ and every $\delta>0$,

$$
\lim_{N\to\infty}\mathbb P^N\Bigl(\Bigl|\frac1N\sum_{u\in\mathbb Z}J\Bigl(\frac uN\Bigr)\eta^N_t(u)-\int_{\mathbb R}J(x)\,\rho(t,x)\,dx\Bigr|>\delta\Bigr)=0 .
$$

Here $\rho$ is the unique [entropy solution](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md) of $\partial_t\rho+(p-q)\,\partial_x\bigl(\rho(1-\rho)\bigr)=0$ with initial data $\rho_0$. That is, for every constant $c\in\mathbb R$, in the sense of distributions on $(0,\infty)\times\mathbb R$,

$$
\partial_t|\rho-c|+(p-q)\,\partial_x\Bigl(\operatorname{sign}(\rho-c)\bigl(\rho(1-\rho)-c(1-c)\bigr)\Bigr)\le0,
$$

and $\lim_{t\to0}\int_{|x|\le k}|\rho(t,x)-\rho_0(x)|\,dx=0$ for every $k>0$.

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md): uniqueness of the limit.

## Proof depends on

- [Microscopic entropy inequalities for block averages of one-dimensional ASEP](asep-microscopic-entropy-inequalities.md)
- [Two-block estimate for one-dimensional nearest-neighbour exclusion](asep-two-block-estimate.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)

## Expansion

State the source's stronger path-space form, Theorem 5.1 (p. 430). The laws of the empirical measures $\alpha^N(t,dx)=N^{-1}\sum_u\delta_{u/N}(dx)\,\eta^N_t(u)$ converge weakly to the Dirac mass at the path $\rho(t,x)\,dx$. These laws live on the Skorokhod space of paths in the Radon measures on $\mathbb R$ with the vague topology. Its prerequisites are:

- tightness of these laws and weak continuity in $t$ of limit paths (Lemma 4.1 and the martingale estimate (4.1)–(4.2), pp. 429–430);
- the entropy inequalities (5.1) for limit points, which in this nearest-neighbour case follow from the microscopic inequalities and the two-block estimate through (6.6) and the functionals $V_c$ (pp. 441–442);
- the initial condition (5.2), from Lemma 5.6(a) for Lipschitz initial densities with compact support (Step 1 of the proof of Lemma 5.2, p. 432);
- the extension from these densities to integrable ones, by the coupling estimates (5.8)–(5.11) (Step 2, pp. 432–433), and then to bounded ones, by the finite-propagation bounds (5.18)–(5.19) (proof of Theorem 5.1, pp. 437–438).

The source presents the convergence in probability above as a consequence of Theorem 5.1 (p. 420).

## Remarks

The source's claims beyond the statement above:

- Rezakhanlou proves the theorem on $\mathbb Z^d$ for simple exclusion with a finite-range jump law $p(\cdot)$ such that $p(z)+p(-z)$ is irreducible, and also for zero-range processes (Assumptions 1.1, p. 419; Theorem 1.3, p. 420).
- He notes that "if $\rho$ is continuous, we may choose $\rho_{u,N}=\rho(u/N)$" (p. 420).
- He notes that the proof in §6, for nearest-neighbour jumps, "does not use any existence theory, therefore establishing the existence of entropy solutions using probabilistic arguments" (p. 420).

For Bernoulli product initial data with one density on each half-line, the earlier [almost sure limit of Benassi and Fouque](asep-riemann-initial-data-strong-law.md) gives the profile explicitly.

## Sources

- F. Rezakhanlou, *Hydrodynamic limit for attractive particle systems on $\mathbb Z^d$*, Comm. Math. Phys. 140 (1991), 417–448, [DOI](https://doi.org/10.1007/BF02099130), read in the [Project Euclid copy](https://projecteuclid.org/euclid.cmp/1104248092):
  - §1, (1.3)–(1.7), Assumptions 1.1, Notation 1.2 and Theorem 1.3, pp. 418–420;
  - §2, p. 422, for the measures $\nu^\rho$ in the exclusion case;
  - §5, Theorem 5.1, p. 430.
