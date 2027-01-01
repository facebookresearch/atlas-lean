# Encoding Variable

The variables of `AlgCircuit(f,s,ℓ)` (Table 2 in Definition 3.1 of Garlík, Gryaznov, Lu,
Santhanam and Tzameret, arXiv:2610.33938v1 (2026)), for gates `v`, inputs `b` and gates `w` in
`Fin s`, input variables `u_j` with `j : Fin n` and monomials `m` of total degree at most `ℓ`, with
their intended meaning: `coefficient m v`, the coefficient of `m` in the polynomial computed by gate
`v`; `inputCoefficient m v b`, the coefficient of `m` in the polynomial computed by the `b`th
input of `v`; `gateType v`, `0` if `v` is a `+` gate and `1` if it is a `×` gate;
`inputType v b`, `1` if the `b`th input of `v` is a gate and `0` if it is a variable or a
constant; `inputVariableType v b`, `1` if that input is a variable and `0` if it is a constant;
`inputConstant v b`, the value of a constant input; `inputVariable v b j`, `1` if and only if a
variable input is `u_j`; `inputNode v b w`, `1` if and only if a gate input is gate `w` (only
`w < v` occurs in `AlgCircuit`). Gate and input indices are zero-based.
