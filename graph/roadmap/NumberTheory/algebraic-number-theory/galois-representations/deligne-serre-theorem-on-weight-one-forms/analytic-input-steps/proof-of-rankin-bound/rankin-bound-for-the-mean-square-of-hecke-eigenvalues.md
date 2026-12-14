# Rankin's bound for the mean square of Hecke eigenvalues

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer, and let $f = \sum_n c_n q^n \ne 0$ be a cusp form of
[type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the Hecke
operators $T_p$, $p \nmid N$, with eigenvalues $a_p$: for every prime $p \nmid N$ and every $n$, $c_{pn} + \varepsilon(p) p^{k-1} c_{n/p} = a_p c_n$, with $c_{n/p} = 0$ when $p \nmid n$. Then the series $\sum_{p \nmid N} |a_p|^2 p^{-s}$, over the primes
not dividing $N$, converges for every real $s > k$, and there is a constant $C$ such that

$$\sum_{p \nmid N} |a_p|^2 p^{-s} \le \log\bigl(1/(s-k)\bigr) + C \qquad (k < s \le k + 1).$$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Proposition 5.1 and (5.1.1), p. 518 ("Soit f une forme
  modulaire parabolique de type (k, ε) sur Γ₀(N), non identiquement nulle. On suppose que f est fonction propre des
  $T_p$, $p \nmid N$, avec pour valeurs propres $a_p$"), and Démonstration 5.2, pp. 518–519; §1.5, p. 509, for forms of
  type $(k, \varepsilon)$; (1.6.1), p. 509, for $T_p$; §1.7 and (1.7.2), p. 509; §1.8, pp. 509–510; §1.9, p. 510, for
  the decomposition into primitive forms of levels $N_i$ dividing $N$.
- J.-P. Serre, *Cours d'arithmétique*, Presses Universitaires de France, Paris (1970), p. 112, for Landau's lemma, as
  cited in Deligne–Serre (1974), p. 519; not read.
