# Uhlmann's majorization theorem

**Uhlmann's majorization theorem** (Nielsen and Chuang, Theorem 12.13). For Hermitian matrices
`H` and `K`, the eigenvalues of `H` are majorized by those of `K` iff `H` is a convex combination of
unitary conjugates of `K`, `H = ∑ⱼ pⱼ Uⱼ K Uⱼ†`.

Lean variant: majorization is written out as equal eigenvalue sums together with: every sum of `k`
eigenvalues of `H` is at most some sum of `k` eigenvalues of `K`. This is AxQM's `Majorize`, which
bounds each such sum by the largest sum of `k` eigenvalues of `K`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 12.13; restated from Axiomatic AI's AxQM `Matrix.IsHermitian.majorize_iff_exists_sum_smul_unitary_conj` (`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`, Axiomatic-AI/AxQM@2ccf167, Apache-2.0).
