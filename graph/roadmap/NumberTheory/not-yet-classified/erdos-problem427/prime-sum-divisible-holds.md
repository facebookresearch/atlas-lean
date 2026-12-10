# Prime Sum Divisible holds

Resolved true: Positive. For a fixed starting index n and modulus d, Shiu gives a run of d
consecutive primes all congruent to 1 mod d after index n. The partial sums across that run take
every residue mod d, so some k>0 has d dividing p_{n+1}+...+p_{n+k} (Pilatte's argument, as
recorded). The Lean target uses zero-based Nat.nth, so its sum over [n, n+k) is the source's
p_{n+1}+...+p_{n+k}. k≠0 excludes the empty sum and d≠0 excludes the degenerate modulus. The
upstream Lean proof is only conditional on Shiu, but Shiu's theorem is peer-reviewed. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- Erdos Problems #427, https://www.erdosproblems.com/427; D. K. L. Shiu, Strings of congruent primes, J. London Math. Soc. (2) 61 (2000), no. 2, 359-373, https://doi.org/10.1112/S0024610799007863. Moved from `OpenConjectures/NumberTheory/ErdosProblem427`.
