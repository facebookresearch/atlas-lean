/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Nat.Choose.Sum
public import MathlibExt.RingTheory.PowerSeries.BinomialProduct

/-!
# The restricted dual of a primitive polynomial algebra

Use the additive (primitive), not group-like, coproduct. A functional lies in the graded dual
when it vanishes on all sufficiently high powers, not merely because each polynomial has
finite support. The bialgebra structure is scoped to this namespace.
-/

@[expose] public noncomputable section

open Polynomial TensorProduct WithConv
open scoped TensorProduct

namespace PrimitivePolynomialDual

variable (R : Type*) [CommRing R]

/-- **Primitive polynomial coproduct.** For an even-degree polynomial generator over a
commutative ring, the coproduct substitutes $X\otimes 1+1\otimes X$ for $X$ in the ordinary
tensor square. The counit is evaluation at zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. -/
def diagonal : R[X] →ₐ[R] (R[X] ⊗[R] R[X]) := aeval (X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X)

scoped instance primitiveBialgebra : Bialgebra R R[X] :=
  Bialgebra.ofAlgHom (diagonal R) (aeval (0 : R))
    (Polynomial.algHom_ext (by simp [diagonal, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def, add_assoc]))
    (Polynomial.algHom_ext (by simp [diagonal])) (Polynomial.algHom_ext (by simp [diagonal]))

scoped instance primitiveCocomm : Coalgebra.IsCocomm R R[X] where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R R[X] R[X]).toAlgHom.comp (diagonal R) = diagonal R :=
      Polynomial.algHom_ext (by simp [diagonal, add_comm])
    exact congrArg AlgHom.toLinearMap h

abbrev Full := WithConv (Module.Dual R R[X])

lemma dual_ext {f g : Full R} (h : ∀ n : ℕ, f (X ^ n) = g (X ^ n)) : f = g := by
  apply WithConv.ext; apply (basisMonomials R).ext; intro n
  simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h n

abbrev reader (n : ℕ) : Full R := toConv (lcoeff R n)

lemma reader_power (i n : ℕ) : reader R i (X ^ n) = if n = i then 1 else 0 := by
  change (X ^ n : R[X]).coeff i = _; rw [coeff_X_pow]; simp only [eq_comm]

/-- **The convolution product evaluated on a power.** On the $n$th power of the primitive
even generator, the product of two functionals sums their values in complementary degrees,
weighted by the binomial coefficients. This formula holds on the full linear dual as well.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290, for the primitive coproduct
and dual basis products. The evaluation formula is its linear extension. -/
theorem conv_power (f g : Full R) (n : ℕ) : (f * g) (X ^ n) =
    ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • (f (X ^ ij.1) * g (X ^ ij.2)) := by
  rw [LinearMap.convMul_apply]
  change LinearMap.mul' R R ((TensorProduct.map f.ofConv g.ofConv) (diagonal R (X ^ n))) = _
  rw [map_pow, diagonal, aeval_X, (Commute.all _ _).add_pow']
  simp only [map_sum, map_nsmul, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

def values (f : Full R) : PowerSeries R := PowerSeries.mk fun n => f (X ^ n)

lemma values_mul (f g : Full R) : values R (f * g) =
    MetaMathlibExt.binomialProduct (values R f) (values R g) := by
  ext n
  rw [MetaMathlibExt.coeff_binomialProduct]; simp only [values, PowerSeries.coeff_mk, conv_power,
    nsmul_eq_mul, mul_assoc]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

lemma reader_zero : reader R 0 = 1 := by
  apply dual_ext; intro n; rw [reader_power, LinearMap.convOne_apply]
  change (if n = 0 then 1 else 0) = aeval (0 : R) (X ^ n)
  cases n <;> simp

/-- **Product of two coefficient functionals.** In the graded dual of an even primitive
polynomial generator, multiplying the degree-$i$ and degree-$j$ coefficient functionals
gives $\binom{i+j}{i}$ times the degree-$(i+j)$ coefficient functional, over any
commutative coefficient ring. No division by a factorial is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290. -/
theorem reader_mul (i j : ℕ) : reader R i * reader R j = (i + j).choose i • reader R (i + j) := by
  apply dual_ext; intro n; rw [conv_power]
  change _ = (i + j).choose i • reader R (i + j) (X ^ n)
  simp only [lcoeff_apply, coeff_X_pow]
  by_cases hn : n = i + j
  · subst n; rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.mpr rfl)]
    · simp
    · rintro ⟨a, b⟩ _ h
      by_cases ha : a = i
      · have hb : b ≠ j := fun e => h (Prod.ext ha e); simp [Ne.symm hb]
      · simp [Ne.symm ha]
  · rw [ite_eq_right (Ne.symm hn), smul_zero]; apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab; have he := Finset.mem_antidiagonal.mp hab
    by_cases ha : a = i
    · have hb : b ≠ j := fun e => hn (he.symm.trans (congrArg₂ (· + ·) ha e)); simp [Ne.symm hb]
    · simp [Ne.symm ha]

/-- **Finite-degree functionals on a polynomial algebra.** The restricted dual consists of
linear functionals vanishing on every power above some bound. These functionals form a
subalgebra for primitive convolution; a functional in the unrestricted linear dual need not have
finite degree support.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Proposition 3C.10 and Example 3C.11, printed p. 290,
for the degreewise dual. The support criterion gives its direct-sum realization. -/
def finiteDual : Subalgebra R (Full R) where
  carrier := {f | ∃ N : ℕ, ∀ n, N < n → f (X ^ n) = 0}
  algebraMap_mem' r := ⟨0, fun n hn => by
    rw [LinearMap.convAlgebraMap_apply]; change r * (aeval (0 : R) (X ^ n)) = 0; simp [hn.ne']⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩; exact ⟨max N M, fun n h => by
      change f (X ^ n) + g (X ^ n) = 0; rw [hN _ (by omega), hM _ (by omega), add_zero]⟩
  mul_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩; refine ⟨N + M, fun n h => ?_⟩
    rw [conv_power]; apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hab
    have he := Finset.mem_antidiagonal.mp hab
    by_cases ha : N < a
    · simp [hN _ ha]
    · have hb : M < b := by omega
      simp [hM _ hb]

abbrev alpha (i : ℕ) : finiteDual R := ⟨reader R i, i, fun n hn => by simp [hn.ne]⟩

lemma alpha_zero : alpha R 0 = 1 := Subtype.ext (reader_zero R)
lemma alpha_mul (i j : ℕ) : alpha R i * alpha R j = (i + j).choose i • alpha R (i + j) :=
  Subtype.ext (reader_mul R i j)

end PrimitivePolynomialDual
