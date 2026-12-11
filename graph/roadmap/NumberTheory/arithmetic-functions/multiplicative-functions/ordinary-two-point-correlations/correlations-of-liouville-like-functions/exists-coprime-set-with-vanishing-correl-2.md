# Exists Coprime Set With Vanishing Correlations (claim)

There is a set $A$ of pairwise coprime integers $a \ge 2$ such that for every $k \ge 1$ and all
distinct natural numbers $h_1, \dots, h_k$,
$\frac1X \sum_{n=1}^{X} \pi_A(n + h_1) \cdots \pi_A(n + h_k) \to 0$ as $X \to \infty$, where
$\pi_A(n) = (-1)^{\#\{a \in A : a \mid n\}}$.

This answers the second question of [AimPL Problem 7.2](exists-coprime-set-with-vanishing-correl.md)
in the affirmative. Klurman, Mangerel and Teräväinen (2026) prove the stronger statement that, for
every set $P$ of primes of relative density $0$ with $\sum_{p \in P} 1/p = \infty$ and all distinct
$h_1, \dots, h_k$,
$\frac1x \sum_{n \le x} (-1)^{\omega_P(n + h_1)} \cdots (-1)^{\omega_P(n + h_k)} \to 0$,
where $\omega_P(n)$ is the number of primes of $P$ dividing $n$ (arXiv:2304.05344v2, Theorem 2.1,
p. 5); they note that this settles the problem in a strong form (§2.1).

## Sources

- AimPL: Sarnak's conjecture, Problem 7.2, http://aimpl.org/sarnakconjecture/7/ (remark: settled by the preprint arXiv:2304.05344 for suitable sets of primes); resolution: O. Klurman, A. P. Mangerel and J. Teräväinen, On Elliott's conjecture and applications, Proc. London Math. Soc. 133 (2026), arXiv:2304.05344, Theorem 2.1: for f(n) = (-1)^{ω_P(n)}, P a set of primes of relative density 0 in the primes with Σ_{p∈P} 1/p = ∞, and a_i h_j ≠ a_j h_i for i ≠ j, (1/x) Σ_{n≤x} f(a_1 n + h_1) ⋯ f(a_k n + h_k) → 0; Section 2.1 presents it as settling de la Rue's AIM Problem 7.2, and the AimPL remark cites the preprint, https://doi.org/10.1112/plms.70205.
