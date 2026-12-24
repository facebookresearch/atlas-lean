# The Fermat polynomial takes integer values

For every prime number $p$ and every integer $m$, including multiples of $p$,

$$
p\mid m^p-m.
$$

In polynomial notation, $F_p(T)=(T^p-T)/p$ in $\mathbb Q[T]$ satisfies $F_p(m)\in\mathbb Z$ for every $m\in\mathbb Z$.

## Sources

- Geoffroy Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, §1, the example immediately before Notation 1.4, p. 4 of the author’s copy.
- Mathlib, [Int.prime_dvd_pow_self_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L624 "Int.prime_dvd_pow_self_sub"), in divisibility form.
