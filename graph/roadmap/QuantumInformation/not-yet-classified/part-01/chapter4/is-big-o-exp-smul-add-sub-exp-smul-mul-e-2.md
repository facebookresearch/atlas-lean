# The second-order Baker–Campbell–Hausdorff formula

In a Banach algebra, as `t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) exp(-½t²•⁅x, y⁆) = O(t³)`, where `⁅x, y⁆ = xy - yx` is the
commutator. So the symmetric second-order correction that turns the naive splitting `exp(t•x)
exp(t•y)` into an `O(t³)` approximation of `exp(t•(x+y))` is exactly `exp(-½t²•⁅x, y⁆)`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.105): `e^{(A+B)Δt} = e^{AΔt} e^{BΔt} e^{-½[A,B]Δt²} + O(Δt³)`. The exponent `t²•(-½•⁅x, y⁆)`
of the third factor is `-½[x, y]Δt²`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49; formalized by Axiomatic AI as `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie` in `AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
