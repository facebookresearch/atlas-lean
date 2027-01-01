/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Adjoining a square root of a root of unity

Let `L` be a field of characteristic zero in the `l × l` matrices over a division ring, `l ≠ 0`. Let
a matrix `v` act on `L` as the square of an automorphism `δ` with `(δ ^ 2) ^ n = 1`, and let `v ^ n`
be the image of an element `ε` of order `2 ^ s`, `s ≥ 1`, that `δ` fixes. Let `ξ ∈ L` have order `q`
and be fixed by `(δ ^ 2) ^ i` only when `n ∣ i`. Then there are, in matrices of a size `j ≠ 0` with
`j ≤ 2 * l`, a field `F` of characteristic zero and a matrix `w` that acts on `F` as an automorphism
`τ` with `τ ^ n = 1`, such that `w ^ n` is the image of `z ^ 2` for an element `z` of order
`2 ^ (s + 1)` that `τ` fixes, and some element of `F` of order `q` is fixed by `τ ^ i` only when
`n ∣ i` (`exists_square_extension`).

If `ε` is a square in `L`, take `F = L`. Otherwise `F` is the quadratic extension of `L` by a square
root of `ε`, acting on pairs.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Matrix

variable {L E : Type} [Field L] [DivisionRing E] {l n s q : ℕ}

private theorem root_order {F : Type} [Field F] {z : F} (hs : 0 < s)
    (h : orderOf (z ^ 2) = 2 ^ s) : orderOf z = 2 ^ (s + 1) := by
  refine orderOf_eq_prime_pow (fun hz => ?_) (by rw [pow_succ', pow_mul, ← h, pow_orderOf_eq_one])
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ', pow_mul, ← orderOf_dvd_iff_pow_eq_one, h, Nat.pow_dvd_pow_iff_le_right'] at hz
  exact (Nat.lt_succ_self t).not_ge hz

private def doubleAction (ε : L) : QuadraticAlgebra L ε 0 →+* Matrix (Fin 2) (Fin 2) L where
  toFun a := !![a.re, ε * a.im; a.im, a.re]
  map_one' := by
    change (!![(1 : L), ε * 0; 0, 1] : Matrix (Fin 2) (Fin 2) L) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def doubleAut (ε : L) (σ : L ≃+* L) (hσ : σ ε = ε) :
    QuadraticAlgebra L ε 0 ≃+* QuadraticAlgebra L ε 0 where
  toFun a := ⟨σ a.re, σ a.im⟩
  invFun a := ⟨σ.symm a.re, σ.symm a.im⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [hσ]

private theorem doubleAut_pow (ε : L) (σ : L ≃+* L) (hσ : σ ε = ε) (i : ℕ)
    (a : QuadraticAlgebra L ε 0) :
    (doubleAut ε σ hσ ^ i) a = ⟨(σ ^ i) a.re, (σ ^ i) a.im⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, pow_succ', RingAut.mul_apply,
      RingAut.mul_apply]; rfl

private theorem doubleAction_aut (ε : L) (σ : L ≃+* L) (hσ : σ ε = ε)
    (a : QuadraticAlgebra L ε 0) (i j : Fin 2) :
    doubleAction ε (doubleAut ε σ hσ a) i j = σ (doubleAction ε a i j) := by
  fin_cases i <;> fin_cases j <;> simp [doubleAction, doubleAut, hσ]

private theorem doubleAction_base (ε a : L) :
    doubleAction ε (algebraMap L (QuadraticAlgebra L ε 0) a) = Matrix.scalar (Fin 2) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleAction, Matrix.scalar_apply]

-- Adjoining a square root of `ε`, which has order `2 ^ s`, at most doubles the size of the
-- matrices.
public theorem exists_square_extension [CharZero L] [NeZero l]
    (ι : L →+* Matrix (Fin l) (Fin l) E) (δ : L ≃+* L) (ξ ε : L)
    (v : Matrix (Fin l) (Fin l) E) (hs : 0 < s) (hε : orderOf ε = 2 ^ s)
    (hξ : orderOf ξ = q) (hfix : δ ε = ε) (hτ : (δ ^ 2) ^ n = 1)
    (hfaith : ∀ i : ℕ, ((δ ^ 2) ^ i) ξ = ξ → n ∣ i)
    (hv : v ^ n = ι ε) (hc : ∀ a, v * ι a = ι ((δ ^ 2) a) * v) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (j : ℕ) (_ : NeZero j), j ≤ 2 * l ∧
      ∃ (ρ : F →+* Matrix (Fin j) (Fin j) E) (τ : F ≃+* F) (y z : F)
        (w : Matrix (Fin j) (Fin j) E), orderOf z = 2 ^ (s + 1) ∧ orderOf y = q ∧
        τ z = z ∧ τ ^ n = 1 ∧ (∀ i : ℕ, (τ ^ i) y = y → n ∣ i) ∧
        w ^ n = ρ (z ^ 2) ∧ ∀ a, w * ρ a = ρ (τ a) * w := by
  by_cases hsq : ∃ z : L, z ^ 2 = ε
  · obtain ⟨z, hz⟩ := hsq
    refine ⟨L, inferInstance, inferInstance, l, inferInstance, by omega, ι, δ ^ 2, ξ, z,
      v, root_order hs (by rw [hz, hε]), hξ, ?_, hτ, hfaith, by rw [hz]; exact hv, hc⟩
    have he : δ z ^ 2 = z ^ 2 := by rw [← map_pow, hz, hfix]
    rw [sq, RingAut.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  let F := QuadraticAlgebra L ε 0
  let : Fact (∀ r : L, r ^ 2 ≠ ε + 0 * r) := ⟨fun r h => hsq ⟨r, by simpa using h⟩⟩
  let f := algebraMap L F
  have hf : Function.Injective f := QuadraticAlgebra.algebraMap_injective
  let : CharZero F := ⟨fun a b h => by
    apply (Nat.cast_injective (R := L))
    apply hf
    rw [map_natCast, map_natCast]
    exact h⟩
  let z : F := QuadraticAlgebra.omega
  have hz : z ^ 2 = f ε := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  let σ := δ ^ 2
  have hσε : σ ε = ε := by simp only [σ, sq, RingAut.mul_apply, hfix]
  let τ := doubleAut ε σ hσε
  let B := Matrix (Fin l) (Fin l) E
  let R : F →+* Matrix (Fin 2) (Fin 2) B := ι.mapMatrix.comp (doubleAction ε)
  let D : Matrix (Fin 2) (Fin 2) B ≃+* Matrix (Fin (2 * l)) (Fin (2 * l)) E :=
    (Matrix.compRingEquiv (Fin 2) (Fin l) E).trans (Matrix.reindexRingEquiv E finProdFinEquiv)
  let U := Matrix.scalar (Fin 2) v
  refine ⟨F, inferInstance, inferInstance, 2 * l, inferInstance, le_rfl, D.toRingHom.comp R,
    τ, f ξ, z, D U, root_order hs ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    exact (orderOf_injective f.toMonoidHom hf ε).trans hε
  · exact (orderOf_injective f.toMonoidHom hf ξ).trans hξ
  · change (⟨σ 0, σ 1⟩ : QuadraticAlgebra L ε 0) = ⟨0, 1⟩
    rw [map_zero, map_one]
  · apply RingEquiv.ext
    intro x
    rw [doubleAut_pow, show σ ^ n = 1 from hτ]
    rfl
  · intro i hi
    apply hfaith i
    have h := congrArg QuadraticAlgebra.re hi
    rw [doubleAut_pow] at h
    exact h
  · change D U ^ n = D (R (z ^ 2))
    rw [← map_pow, hz]
    apply congrArg D
    change Matrix.scalar (Fin 2) v ^ n = ι.mapMatrix (doubleAction ε (f ε))
    rw [← map_pow, hv, doubleAction_base, RingHom.mapMatrix_apply]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite ι]
  · intro a
    change D U * D (R a) = D (R (τ a)) * D U
    rw [← map_mul, ← map_mul]
    apply congrArg D
    apply Matrix.ext
    intro i j
    rw [show U = Matrix.diagonal (fun _ => v) from Matrix.scalar_apply v, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    change v * ι (doubleAction ε a i j) = ι (doubleAction ε (doubleAut ε σ hσε a) i j) * v
    rw [doubleAction_aut]
    exact hc _

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
