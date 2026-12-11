# Sharpness of Legendre's Theorem

The strict inequality cannot be relaxed to `≤`: it is
*not* true that every rational `q` with `|ξ - q| ≤ 1 / (2 * q.den ^ 2)` is a convergent of `ξ`.

This is *Nielsen & Chuang* Theorem 5.1 read literally, with its non-strict hypothesis `≤`; the
faithful, correct statement is the strict form.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 5.1; formalized by Axiomatic AI as `Real.not_forall_exists_convs_eq_of_abs_sub_le` in `AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band small).
