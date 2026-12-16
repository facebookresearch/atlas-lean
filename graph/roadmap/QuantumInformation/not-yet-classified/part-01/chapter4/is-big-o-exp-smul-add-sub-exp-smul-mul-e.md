# First-order error of the Lie–Trotter splitting of two exponentials

In a Banach algebra, as
`t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) = O(t²)`,
so replacing `exp(t•(x+y))` by the ordered product `exp(t•x) exp(t•y)` incurs only a second-order
error, even when `x` and `y` do **not** commute.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.103): with `x = i·A`, `y = i·B` it reads `e^{i(A+B)Δt} = e^{iAΔt} e^{iBΔt} + O(Δt²)`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49; formalized by Axiomatic AI as `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul` in `AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
