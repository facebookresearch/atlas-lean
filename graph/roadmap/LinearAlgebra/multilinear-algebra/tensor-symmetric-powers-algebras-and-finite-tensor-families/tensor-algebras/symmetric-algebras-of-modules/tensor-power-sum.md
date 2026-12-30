# The tensor algebra as a direct sum of tensor powers

Let $R$ be a commutative semiring and $M$ an $R$-semimodule. Write $T_R(M)$ for the tensor algebra and $j:M\to T_R(M)$ for its canonical linear map. There is an $R$-algebra isomorphism

$$
T_R(M)\longrightarrow \bigoplus_{n\geq 0} M^{\otimes_R n}
$$

that sends $j(m)$ to $m$ in the degree-one summand. Here $M^{\otimes_R n}$ is the tensor product of $n$ copies of $M$ over $R$. Multiplication on the direct sum concatenates pure tensors; the empty tensor in degree zero is the unit.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TensorAlgebra.equivDirectSum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorAlgebra/ToTensorPower.lean#L161 "TensorAlgebra.equivDirectSum") and [TensorAlgebra.toDirectSum_ι](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorAlgebra/ToTensorPower.lean#L91 "TensorAlgebra.toDirectSum_ι"); for the unit and multiplication, [TensorPower.gOne](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorPower/Basic.lean#L67 "TensorPower.gOne") and [TensorPower.tprod_mul_tprod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorPower/Basic.lean#L137 "TensorPower.tprod_mul_tprod").
