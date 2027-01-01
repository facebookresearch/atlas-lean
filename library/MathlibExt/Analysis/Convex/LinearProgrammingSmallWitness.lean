/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingBasic
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant

/-!
# Small integer weights for homogeneous inequalities

Add a slack per inequality and take a basic point with total weight one. Appending the
vanishing-coordinate equations gives a full-column-rank system. Its Gram determinant
clears all denominators at once; Hadamard's inequality bounds the number of bits needed.
-/

namespace MathlibExt.Analysis.Convex.LPBasic

open Matrix

private theorem clearDenominators {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (b : I → ℤ) (k : ℕ) (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ k)
    (z : J → ℝ) (hz : 0 ≤ z) (he : (A.map Int.cast) *ᵥ z = (fun i => (b i : ℝ)))
    (hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ 2 ^ ((Fintype.card I + 2 * k) * Fintype.card J) ∧
      ∀ j, ∃ n : ℕ, (n : ℝ) = d * z j := by
  classical
  let M := A.map (Int.cast : ℤ → ℝ)
  let G := Aᵀ * A
  let f := Int.castRingHom ℝ
  have hG : f.mapMatrix G = Mᴴ * M := by
    ext i j
    simp [RingHom.mapMatrix_apply, M, f, G, Matrix.mul_apply]
  have hp := PosDef.conjTranspose_mul_self M hinj
  have hd : (G.det : ℝ) = (Mᴴ * M).det := (f.map_det G).trans (congrArg det hG)
  have hpos : 0 < G.det := by
    have h : (0 : ℝ) < G.det := by rw [hd]; exact hp.det_pos
    exact_mod_cast h
  have hcast : (G.det.toNat : ℝ) = (Mᴴ * M).det := by
    rw [← hd, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  refine ⟨G.det.toNat, by omega, ?_, fun j => ?_⟩
  · rw [hcast, pow_mul]
    refine hp.posSemidef.det_le_prod_diag.trans ?_
    have hb (j : J) : (Mᴴ * M) j j ≤ (2 : ℝ) ^ (Fintype.card I + 2 * k) := by
      rw [Matrix.mul_apply, pow_add, Nat.mul_comm 2 k, pow_mul]
      calc
        _ ≤ ∑ _i : I, ((2 : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [conjTranspose_apply, star_trivial, ← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) _
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast
            (Nat.lt_two_pow_self (n := Fintype.card I)).le) (sq_nonneg _)
    simpa using Finset.prod_le_prod₀
      (s := Finset.univ) (f := fun i => (Mᴴ * M) i i)
      (fun _ _ => hp.posSemidef.diag_nonneg) (fun i _ => hb i)
  · let u := G.adjugate *ᵥ (Aᵀ *ᵥ b)
    have hu : f ∘ (Aᵀ *ᵥ b) = (Mᴴ * M) *ᵥ z := by
      rw [← mulVec_mulVec, show M *ᵥ z = _ from he]
      funext i
      simp [M, f, mulVec, dotProduct]
    have hval : (u j : ℝ) = G.det.toNat * z j := by
      change f ((G.adjugate *ᵥ (Aᵀ *ᵥ b)) j) = _
      rw [f.map_mulVec, hu]
      change (f.mapMatrix G.adjugate *ᵥ (Mᴴ * M) *ᵥ z) j = _
      rw [f.map_adjugate, hG, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, hcast]
      rfl
    have hnn : 0 ≤ u j := by
      have h : (0 : ℝ) ≤ u j := hval.symm ▸ mul_nonneg (Nat.cast_nonneg _) (hz j)
      exact_mod_cast h
    exact ⟨(u j).toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, hval]⟩

private theorem basicWeights {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (b : I → ℤ) (k : ℕ) (hA : ∀ i j, |(A i j : ℝ)| ≤ 2 ^ k)
    (x : J → ℝ) (hx : 0 ≤ x) (he : (A.map Int.cast) *ᵥ x = (fun i => (b i : ℝ))) :
    ∃ z : J → ℝ, 0 ≤ z ∧ (A.map Int.cast) *ᵥ z = (fun i => (b i : ℝ)) ∧
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ 2 ^ ((Fintype.card I + Fintype.card J + 2 * k) *
        Fintype.card J) ∧ ∀ j, ∃ n : ℕ, (n : ℝ) = d * z j := by
  classical
  obtain ⟨z, hz, hez, -, hb⟩ := exists_basic_optimal (A.map (Int.cast : ℤ → ℝ)).mulVecLin
    0 (fun i => (b i : ℝ)) hx he (fun _ _ _ => le_rfl)
  let D : J → ℤ := fun j => if z j = 0 then 1 else 0
  let B : Matrix (I ⊕ J) J ℤ := of (Sum.elim A (diagonal D))
  have hB (i) (j) : |(B i j : ℝ)| ≤ 2 ^ k := by
    cases i with
    | inl i => exact hA i j
    | inr i =>
      change |((diagonal D i j : ℤ) : ℝ)| ≤ _
      rw [diagonal_apply]
      unfold D
      split_ifs <;> simp [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
  have bot (v : J → ℝ) (j : J) : ((B.map Int.cast) *ᵥ v) (.inr j) = (D j : ℝ) * v j := by
    change ∑ i, ((diagonal D j i : ℤ) : ℝ) * v i = _
    simp [diagonal_apply]
  refine ⟨z, hz, hez, ?_⟩
  rw [← Fintype.card_sum]
  apply clearDenominators B (Sum.elim b 0) k hB z hz
  · funext i
    cases i with
    | inl i => exact congrFun hez i
    | inr i => rw [bot]; by_cases h : z i = 0 <;> simp [D, h]
  · intro u v huv
    apply sub_eq_zero.mp
    have h : (B.map Int.cast) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    apply hb _ (funext fun i => congrFun h (.inl i))
    intro j hj
    have e := congrFun h (.inr j)
    rw [bot] at e
    simpa [D, hj] using e

/-- If finite homogeneous inequalities with integer coefficients of absolute value at most
`2 ^ k` have a nonnegative real solution of sum one, they have a nonzero natural solution.
Each weight has bit length at most `(r + 1 + (m + r) + 2 * k) * (m + r) + 1`, for `r`
inequalities and `m` variables. -/
public theorem exists_small_nat_weights {R S : Type} [Fintype R] [Fintype S]
    (a : R → S → ℤ) (k : ℕ) (ha : ∀ r s, |(a r s : ℝ)| ≤ 2 ^ k)
    (p : S → ℝ) (hp : 0 ≤ p) (hs : ∑ s, p s = 1)
    (hf : ∀ r, 0 ≤ ∑ s, p s * (a r s : ℝ)) :
    ∃ q : S → ℕ, 0 < ∑ s, q s ∧ (∀ r, 0 ≤ ∑ s, (q s : ℝ) * (a r s : ℝ)) ∧
      ∀ s, (q s).size ≤ (Fintype.card R + 1 + (Fintype.card S + Fintype.card R) + 2 * k) *
        (Fintype.card S + Fintype.card R) + 1 := by
  classical
  let A : Matrix (Option R) (S ⊕ R) ℤ := of fun i => match i with
    | none => Sum.elim (fun _ => 1) (fun _ => 0)
    | some r => Sum.elim (a r) (fun j => if j = r then -1 else 0)
  let b : Option R → ℤ := fun i => if i.isSome then 0 else 1
  have hA (i) (j) : |(A i j : ℝ)| ≤ 2 ^ k := by
    have ho : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    cases i <;> cases j <;> simp [A, ha, ho]
    split <;> simp [ho]
  have eq (v : S ⊕ R → ℝ) : (A.map Int.cast) *ᵥ v = (fun i => (b i : ℝ)) ↔
      (∑ s, v (.inl s)) = 1 ∧ ∀ r, (∑ s, v (.inl s) * (a r s : ℝ)) = v (.inr r) := by
    simp [funext_iff, Option.forall, mulVec, dotProduct, Fintype.sum_sum_type, A, b, ite_mul,
      mul_comm, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨z, hz, he, d, hd, hb, hw⟩ := basicWeights A b k hA
    (Sum.elim p (fun r => ∑ s, p s * (a r s : ℝ)))
    (by
      rintro (s|r)
      · exact hp s
      · exact hf r)
    ((eq _).mpr ⟨hs, fun _ => rfl⟩)
  obtain ⟨hsz, hfz⟩ := (eq z).mp he
  choose q hq using fun s => hw (.inl s)
  have htot : ∑ s, q s = d := by
    have h : (∑ s, (q s : ℝ)) = d := by simp only [hq, ← Finset.mul_sum, hsz, mul_one]
    exact_mod_cast h
  refine ⟨q, htot.symm ▸ hd, fun r => ?_, fun s => ?_⟩
  · simp only [hq, mul_assoc, ← Finset.mul_sum, hfz]
    exact mul_nonneg (Nat.cast_nonneg _) (hz _)
  · simp only [Fintype.card_sum, Fintype.card_option] at hb
    have hle := (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    rw [htot] at hle
    rw [Nat.size_le, pow_succ]
    have hb' : d ≤ 2 ^ ((Fintype.card R + 1 + (Fintype.card S + Fintype.card R) + 2 * k) *
        (Fintype.card S + Fintype.card R)) := by exact_mod_cast hb
    omega

end MathlibExt.Analysis.Convex.LPBasic
