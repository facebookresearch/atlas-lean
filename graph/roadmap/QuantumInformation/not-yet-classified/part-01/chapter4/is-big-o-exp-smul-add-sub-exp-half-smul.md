# The symmetric (Strang) splitting

In a Banach algebra, as `t → 0`, `exp(t•(x+y)) -
exp((t/2)•x) exp(t•y) exp((t/2)•x) = O(t³)`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.104).

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49; formalized by Axiomatic AI as `NormedSpace.isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul` in `AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
