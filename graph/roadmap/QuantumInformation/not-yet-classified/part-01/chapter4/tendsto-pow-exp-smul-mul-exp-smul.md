# The Lie product formula

**The Lie product formula** (a.k.a. the **Trotter product formula**; Nielsen & Chuang, *Quantum
Computation and Quantum Information*, Theorem 4.3). In a Banach algebra `𝔸`, for any `x y : 𝔸`,
`lim (exp(x/n) exp(y/n))ⁿ = exp(x + y)`, i.e. `Tendsto (fun n => (exp (n⁻¹ • x) * exp (n⁻¹ • y))
^ n) atTop (𝓝 (exp (x + y)))`. This holds even when `x` and `y` do **not** commute.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 4.3; formalized by Axiomatic AI as `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` in `AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band small).
