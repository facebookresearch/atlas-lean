# Stroock–Varadhan well-posedness and strong Markov property for continuous uniformly elliptic diffusions

If $a$ is bounded, continuous and uniformly positive definite and $b$ is bounded and Borel measurable, then the Stroock–Varadhan martingale problem for $(b, a)$ has exactly one solution from every starting point, and the solutions restart afresh at stopping times.

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md): $W_d = C([0, \infty), \mathbb R^d)$ with coordinate process $X$ and filtration $\mathcal B_t = \sigma(X_u : 0 \le u \le t)$. Let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ be bounded and continuous, and suppose there is $\lambda > 0$ with $\langle \xi, a(t, y)\, \xi \rangle \ge \lambda |\xi|^2$ for all $(t, y) \in [0, \infty) \times \mathbb R^d$ and $\xi \in \mathbb R^d$. Let $b : [0, \infty) \times \mathbb R^d \to \mathbb R^d$ be bounded and Borel measurable. Then:

1. **Well-posedness.** For every $(s, x) \in [0, \infty) \times \mathbb R^d$ the martingale problem for $(b, a)$ starting at $(s, x)$ has exactly one solution $\mathbb P_{s, x}$.
2. **Strong Markov property.** Let $(s, x) \in [0, \infty) \times \mathbb R^d$, let $\tau$ be a $(\mathcal B_t)$-[stopping time](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) with $s \le \tau(\omega) < \infty$ for every $\omega \in W_d$, and let $(\mathbb Q_\omega)_{\omega \in W_d}$ be a [regular conditional distribution](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of $\mathbb P_{s, x}$ given the stopped $\sigma$-algebra $\mathcal B_\tau$. Then for $\mathbb P_{s, x}$-almost every $\omega$, the measures $\mathbb Q_\omega$ and $\mathbb P_{\tau(\omega), \omega(\tau(\omega))}$ agree on $\sigma(X_u : u \ge \tau(\omega))$.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Regular conditional distribution (kernel form)](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Well-posedness for continuous uniformly elliptic diffusion matrices without drift](well-posedness-continuous-elliptic-zero-drift.md)
- [Girsanov's formula adds a bounded drift to a uniformly elliptic martingale problem](girsanov-adds-bounded-drift-to-elliptic-problem.md)
- [Regular conditional laws of a martingale-problem solution at a stopping time](../../../markov-chains/martingale-problems/regular-conditional-laws-of-a-martingale-problem.md)
- [Well-posed martingale problems give strong Markov families](../../../markov-chains/martingale-problems/well-posed-martingale-problems-yield-strong-mark.md)

## Expansion

A proof page must establish:

- Item 1 from [well-posedness without drift](well-posedness-continuous-elliptic-zero-drift.md) and the [Girsanov transfer](girsanov-adds-bounded-drift-to-elliptic-problem.md), whose hypotheses hold with $\Lambda = \sup_{t, y} \|a(t, y)\|$.
- Item 2: for $\mathbb P_{s, x}$-almost every $\omega$, $\mathbb Q_\omega$ solves the martingale problem for $(b, a)$ after time $\tau(\omega)$, starting from $\omega(\tau(\omega))$, by the [regular-conditional-law theorem](../../../markov-chains/martingale-problems/regular-conditional-laws-of-a-martingale-problem.md) applied to the space-time process $(t, X_t)$, whose generator adds $\partial_t$ to $L_t$. Uniqueness from item 1 then identifies it with $\mathbb P_{\tau(\omega), \omega(\tau(\omega))}$ on the paths after $\tau(\omega)$, as in [the strong Markov theorem for well-posed problems](../../../markov-chains/martingale-problems/well-posed-martingale-problems-yield-strong-mark.md).

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7, Remarks 4.14 and 4.15 (p. 68: existence and uniqueness for bounded continuous nondegenerate $a$ with zero drift, and the passage to bounded drift $b$ by Girsanov's formula when the eigenvalues of $a$ are bounded above and below); Chapter 3 (<https://math.nyu.edu/~varadhan/processes/sect5.pdf>), Section 3.6, Lemma 3.7 and the paragraph after it (pp. 44 to 45: the regular conditional distribution of a solution given $\mathcal F_\tau$ is again a solution, so under uniqueness it is the solution started from $(\tau, x(\tau))$, and the solutions are strong Markov).
- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Classics in Mathematics, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28999-2), Chapter 7, Theorem 7.2.1 and Chapter 6, Theorem 6.2.2 (not read; unverified).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.4, Theorem 5.4.28 (not read; unverified).
