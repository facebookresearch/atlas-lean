# Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$

For every natural number $n$, let $d_n = \operatorname{lcm}\{1, 2, \dots, n\}$ (with $d_0 = 1$). Then the natural logarithm of $d_n$ satisfies

$$
\lim_{n \to \infty} \frac{\log d_n}{n} = 1.
$$

## Sources

- Mathlib, [`Nat.tendsto_log_lcmUpto_div_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WeakPNT.lean#L227 "Nat.tendsto_log_lcmUpto_div_atTop"), at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics, Springer, 1976, §4.4 and §4.13.
