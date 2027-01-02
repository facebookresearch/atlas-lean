# Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md): $W_d = C([0, \infty), \mathbb R^d)$ with coordinate process $X$, carrying the topology of uniform convergence on compact time intervals. Let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ and $b : [0, \infty) \times \mathbb R^d \to \mathbb R^d$ be bounded and continuous, and fix $(s, x) \in [0, \infty) \times \mathbb R^d$.

1. **Approximation.** Let $a_n : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ and $b_n : [0, \infty) \times \mathbb R^d \to \mathbb R^d$, $n \ge 1$, be Borel measurable with $\|a_n(t, y)\| + |b_n(t, y)| \le M$ for all $n$, $t$ and $y$, for some constant $M < \infty$, such that $a_n \to a$ and $b_n \to b$ uniformly on compact subsets of $[0, \infty) \times \mathbb R^d$. For each $n$ let $\mathbb P_n$ solve the martingale problem for $(b_n, a_n)$ starting at $(s, x)$. Then the sequence $(\mathbb P_n)$ is tight on $W_d$, and every weak limit point of $(\mathbb P_n)$ solves the martingale problem for $(b, a)$ starting at $(s, x)$.
2. **Existence.** The martingale problem for $(b, a)$ starting at $(s, x)$ has at least one solution.

No ellipticity is assumed: $a$ may be degenerate, even identically zero.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Strong solutions of multidimensional SDEs with bounded Lipschitz time-dependent coefficients](../multidimensional-lipschitz-sde-strong-solutions.md)
- [Equivalence of weak SDE solutions and the Stroock–Varadhan martingale problem](equivalence-weak-sde-and-martingale-problem.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Kolmogorov–Chentsov tightness for continuous real paths](../../../convergence-of-measures/kolmogorov-chentsov-tightness/tightness-from-increment-moments.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

A proof page must establish:

- **A modulus bound depending only on $M$.** For any solution $\mathbb P$ with coefficients bounded by $M$, write $X_t = Y_t + \int_s^t b(r, X_r)\, dr$; the drift part is Lipschitz in $t$ with constant $M$, and $\exp\bigl(\langle \theta, Y_t - Y_s \rangle - \tfrac12 \int_s^t \langle \theta, a(r, X_r) \theta \rangle\, dr\bigr)$ is a martingale for every $\theta \in \mathbb R^d$ (from the martingale problem and Itô's formula). This gives $\mathbb E \exp\langle \theta, Y_t - Y_u \rangle \le \exp\bigl(\tfrac12 M (t - u) |\theta|^2\bigr)$ and hence $\mathbb E |Y_t - Y_u|^4 \le c\, M^2 (t - u)^2$ with $c$ universal.
- **Tightness** of $(\mathbb P_n)$ on $W_d$ from this bound, coordinate by coordinate on each $[0, T]$, by the Kolmogorov–Chentsov criterion (the source uses the Garsia–Rodemich–Rumsey lemma), then Prokhorov's theorem.
- **Passage to the limit.** For $f \in C_c^2(\mathbb R^d)$, $s \le u \le t$ and a bounded continuous $\mathcal B_u$-measurable $\Phi$ on $W_d$, the identity $\mathbb E_n\bigl[\Phi\,(M^{f,n}_t - M^{f,n}_u)\bigr] = 0$ passes to the limit, because the compensated processes $M^{f,n}$ for $(b_n, a_n)$ are uniformly bounded and converge to $M^f$ for $(b, a)$ uniformly on compact subsets of $W_d$, and $M^f_t$ is continuous on $W_d$ since $a$ and $b$ are continuous. The constraint $X_r = x$ for $r \le s$ is a closed condition and passes to the limit.
- **Existence.** Choose smooth $a_n, b_n$ as above for which $a_n = \sigma_n \sigma_n^\top$ with $\sigma_n$ and $b_n$ bounded and Lipschitz in the space variable. One way: mollify $a$ and $b$ and add $n^{-1} I$ to the mollified $a$, so that the positive square root is Lipschitz, since $\|A^{1/2} - B^{1/2}\| \le \|A - B\| / (2 \sqrt{\lambda})$ for symmetric $A, B \ge \lambda I$. The strong solution started at $x$ at time $s$, held at $x$ before time $s$, has a law solving the martingale problem for $(b_n, a_n)$; apply item 1.

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.pdf>), Section 4.4, pp. 57 to 59: existence for bounded continuous $a$ and $b$ by approximation with smoother coefficients (p. 58), Lemma 4.4 (tightness, with a bound depending only on the uniform bound $M$ of the coefficients, p. 58) and Lemma 4.5 (limit points solve the martingale problem, p. 59). The source takes the starting time $s = 0$ without loss of generality.
