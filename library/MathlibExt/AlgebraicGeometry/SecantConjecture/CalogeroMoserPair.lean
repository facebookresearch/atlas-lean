/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SecantConjecture.CalogeroMoser
public import MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Calogero–Moser matrix of a tuple of polynomials

If the Wronskian of a tuple of `p > 0` complex polynomials is `c ∏ j, (X + z j)` with `c ≠ 0` and
pairwise distinct `z j`, there is `κ` such that the tuple corresponds to the pair of matrices
`(diagonal z, Λ)`, where `Λ` is the Calogero–Moser matrix of `(z, κ)`
(`exists_calogeroMoserPair`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- If `(1 - b L)⁻¹` applied to the all-ones vector is polynomial in `b`, some power of `L`
annihilates this vector. -/
lemma exists_pow_mulVec_one (L : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ[X])
    (h : ∀ (b : ℂ) i, (s i).eval b - b * ∑ j, L i j * (s j).eval b = -b) :
    ∃ m, (L ^ m) *ᵥ (1 : Fin n → ℂ) = 0 := by
  have h1 : ∀ i, s i = X * (∑ j, C (L i j) * s j) - X := by
    intro i
    apply Polynomial.funext
    intro b
    simp only [eval_sub, eval_mul, eval_X, eval_finsetSum, eval_C]
    linear_combination h b i
  have h2 : ∀ k, (fun i => (s i).coeff (k + 1)) = -((L ^ k) *ᵥ (1 : Fin n → ℂ)) := by
    intro k
    induction k with
    | zero =>
      ext i
      rw [h1 i, coeff_sub, coeff_X_mul, finsetSum_coeff]
      have h0 : ∀ j, (s j).coeff 0 = 0 := by
        intro j; rw [h1 j]; simp
      simp [h0]
    | succ k ih =>
      ext i
      rw [h1 i, coeff_sub, coeff_X_mul, finsetSum_coeff, coeff_X]
      simp only [coeff_C_mul]
      have : ∀ j, (s j).coeff (k + 1) = -((L ^ k) *ᵥ (1 : Fin n → ℂ)) j := fun j => congrFun ih j
      simp only [this]
      rw [ite_eq_right (by omega), pow_succ', ← mulVec_mulVec, Pi.neg_apply]
      simp only [mul_neg, Finset.sum_neg_distrib, sub_zero]
      rfl
  refine ⟨∑ i, (s i).natDegree, ?_⟩
  have h3 := h2 (∑ i, (s i).natDegree)
  rw [← neg_eq_zero, ← h3]
  ext i
  apply coeff_eq_zero_of_natDegree_lt
  have := Finset.single_le_sum (f := fun i => (s i).natDegree) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

lemma isNilpotent_of_one (L : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    (hz : Function.Injective z) (hL : L * diagonal z - diagonal z * L = 1 - onesMatrix)
    (h1 : ∃ m, (L ^ m) *ᵥ (1 : Fin n → ℂ) = 0) : IsNilpotent L := by
  let K : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | ∃ m, (L ^ m) *ᵥ v = 0}
      add_mem' := by
        rintro v w ⟨a, ha⟩ ⟨b, hb⟩
        have h1 : (L ^ (a + b)) *ᵥ v = 0 := by
          rw [add_comm a b, pow_add, ← mulVec_mulVec, ha, mulVec_zero]
        have h2 : (L ^ (a + b)) *ᵥ w = 0 := by
          rw [pow_add, ← mulVec_mulVec, hb, mulVec_zero]
        exact ⟨a + b, by rw [mulVec_add, h1, h2, add_zero]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c v ⟨a, ha⟩
        exact ⟨a, by rw [mulVec_smul, ha, smul_zero]⟩ }
  have hmem : ∀ v, v ∈ K ↔ ∃ m, (L ^ m) *ᵥ v = 0 := fun v => Iff.rfl
  have hLK : ∀ v, L *ᵥ v ∈ K → v ∈ K := by
    rintro v ⟨m, hm⟩
    exact ⟨m + 1, by rw [pow_succ, ← mulVec_mulVec, hm]⟩
  have hD : ∀ k v, (L ^ k) *ᵥ v = 0 → diagonal z *ᵥ v ∈ K := by
    intro k
    induction k with
    | zero => intro v hv; rw [pow_zero, one_mulVec] at hv; rw [hv, mulVec_zero]; exact K.zero_mem
    | succ k ih =>
      intro v hv
      apply hLK
      have e : L *ᵥ (diagonal z *ᵥ v) =
          diagonal z *ᵥ (L *ᵥ v) + v - (∑ j, v j) • (1 : Fin n → ℂ) := by
        have : L * diagonal z = diagonal z * L + (1 - onesMatrix) := by rw [← hL]; abel
        rw [mulVec_mulVec, this, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec,
          ← add_sub_assoc]
        congr 1
        ext i; simp [onesMatrix, mulVec, dotProduct]
      rw [e]
      refine K.sub_mem (K.add_mem (ih _ ?_) ⟨k + 1, hv⟩) (K.smul_mem _ h1)
      rw [mulVec_mulVec, ← pow_succ, hv]
  have hpoly : ∀ q : ℂ[X], (fun i => q.eval (z i)) ∈ K := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      have := K.add_mem hq hr
      convert this using 1
      ext i; simp
    | monomial k a =>
      have : ∀ k : ℕ, (fun i => z i ^ k) ∈ K := by
        intro k
        induction k with
        | zero =>
          convert (show (1 : Fin n → ℂ) ∈ K from h1) using 1
          ext i; simp
        | succ k ih =>
          obtain ⟨m, hm⟩ := ih
          have := hD m _ hm
          convert this using 1
          ext i; rw [mulVec_diagonal]; ring
      have h2 := K.smul_mem a (this k)
      convert h2 using 1
      ext i; simp
  have htop : ∀ v, v ∈ K := by
    intro v
    have h2 := hpoly (Lagrange.interpolate Finset.univ z v)
    convert h2 using 1
    ext i
    exact (Lagrange.eval_interpolate_at_node v (hz.injOn) (Finset.mem_univ i)).symm
  choose m hm using fun i => (hmem _).mp (htop (Pi.single i 1))
  refine ⟨∑ i, m i, ?_⟩
  ext i j
  have h2 : (L ^ (∑ i, m i)) *ᵥ (Pi.single j 1) = 0 := by
    have h3 : ∑ i, m i = (∑ i ∈ Finset.univ.erase j, m i) + m j := by
      rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [h3, pow_add, ← mulVec_mulVec, hm, mulVec_zero]
  have h3 := congrFun h2 i
  simpa using h3

/-- A Calogero–Moser pair of `f` if `Wr f = c ∏ j, (X + z j)`, `p > 0`, `c ≠ 0`, `z` injective. -/
public theorem exists_calogeroMoserPair (hp : 0 < p) (f : Fin p → ℂ[X]) (z : Fin n → ℂ)
    (hz : Function.Injective z) (c : ℂ) (hc : c ≠ 0) (hW : Wr f = C c * ∏ j, (X + C (z j))) :
    ∃ κ : Fin n → ℂ, CalogeroMoserPair f (diagonal z) (calogeroMoserMatrix z κ) c := by
  have hW0 : Wr f ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (by simpa using hc) (Finset.prod_ne_zero_iff.mpr fun j _ => X_add_C_ne_zero _)
  set ω : Fin n → ℂ[X] := fun j => C c * ∏ k ∈ Finset.univ.erase j, (X + C (z k)) with hω
  have hWω : ∀ j, Wr f = (X + C (z j)) * ω j := by
    intro j
    rw [hW, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hω]; ring
  have hωi : ∀ i, (ω i).eval (-z i) ≠ 0 := by
    intro i
    simp only [hω, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
    have : k ≠ i := by simpa using hk
    intro h
    exact this (hz (by linear_combination h))
  have hωj : ∀ i j, j ≠ i → (ω j).eval (-z i) = 0 := by
    intro i j hij
    simp only [hω, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩) (by ring),
      mul_zero]
  have hωdeg : ∀ j, (ω j).natDegree < n := by
    intro j
    have h1 : (ω j).natDegree ≤ ∑ k ∈ Finset.univ.erase j, 1 := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      exact Finset.sum_le_sum fun k _ => (natDegree_X_add_C _).le
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin] at h1
    have := j.isLt; omega
  clear_value ω
  have hW' : ∀ i j, (derivative (Wr f)).eval (-z i) =
      (ω j).eval (-z i) + (z j - z i) * (derivative (ω j)).eval (-z i) := by
    intro i j
    rw [hWω j]
    simp only [derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
      eval_add, eval_mul, eval_X, eval_C]
    ring
  have hW'i : ∀ i, (derivative (Wr f)).eval (-z i) = (ω i).eval (-z i) := by
    intro i; rw [hW' i i]; ring
  have hωd : ∀ i j, j ≠ i → (derivative (ω j)).eval (-z i) = (ω i).eval (-z i) * (z j - z i)⁻¹ := by
    intro i j hij
    have h1 : z j - z i ≠ 0 := sub_ne_zero.mpr fun h => hij (hz h)
    have h2 := hW' i j
    rw [hW'i, hωj i j hij, zero_add] at h2
    rw [h2]; field_simp
  have hroot : ∀ i, (Wr f).eval (-z i) = 0 := by
    intro i; rw [hWω i]; simp
  have hsing := fun i => exists_jetDetDeriv_of_jetDet_eq_zero hp (jets (-z i) f)
      (by rw [← wronskian_eval, hroot])
    (by rw [← derivative_wronskian_eval hp, hW'i]; exact hωi i)
  choose μ hμ using hsing
  -- normalised values
  set σ : ℂ → Fin n → ℂ := fun b i => (Wr (oneSubDeriv b f)).eval (-z i) / (ω i).eval (-z i) with hσ
  have hdegW : (Wr f).natDegree = n := by
    rw [hW, natDegree_C_mul hc, natDegree_prod _ _ fun j _ => X_add_C_ne_zero _]
    simp
  have hT : ∀ b, Wr (oneSubDeriv b f) = Wr f + ∑ j, C (σ b j) * ω j := by
    intro b
    apply eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := fun i => -z i)
    · intro i _ j _ h; exact hz (neg_injective h)
    · rw [Finset.card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
      intro m hm
      obtain ⟨h1, h2⟩ := wronskian_oneSubDeriv_top f hW0 b
      rw [hdegW] at h1 h2
      have h3 : (∑ j, C (σ b j) * ω j).coeff m = 0 := by
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hωdeg j).trans_le hm), mul_zero]
      rw [coeff_sub, coeff_add, h3, add_zero]
      rcases hm.eq_or_lt with rfl | hlt
      · rw [h2, leadingCoeff, hdegW, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (h1.trans_lt hlt),
          coeff_eq_zero_of_natDegree_lt (hdegW.le.trans_lt hlt), sub_zero]
    · intro i _
      rw [eval_add, hroot, zero_add, eval_finsetSum, Finset.sum_eq_single i]
      · rw [eval_mul, eval_C, hσ, div_mul_cancel₀ _ (hωi i)]
      · intro j _ hj; rw [eval_mul, hωj i j hj, mul_zero]
      · simp
  set κ : Fin n → ℂ := fun i => μ i - (derivative (ω i)).eval (-z i) / (ω i).eval (-z i) with hκ
  have hσeq : ∀ b i, σ b i - b * ∑ j, calogeroMoserMatrix z κ i j * σ b j = -b := by
    intro b i
    have h1 := hμ i b
    rw [← jets_oneSubDeriv, ← wronskian_eval, ← derivative_wronskian_eval hp] at h1
    have h2 : (derivative (Wr (oneSubDeriv b f))).eval (-z i) = (ω i).eval (-z i) * (1 +
        ∑ j ∈ Finset.univ.erase i, σ b j * (z j - z i)⁻¹) +
        σ b i * (derivative (ω i)).eval (-z i) := by
      rw [hT b, derivative_add, derivative_sum, eval_add, eval_finsetSum, hW'i,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [derivative_C_mul, eval_mul, eval_C]
      rw [mul_add, mul_one, Finset.mul_sum]
      have : ∀ j ∈ Finset.univ.erase i, σ b j * (derivative (ω j)).eval (-z i) =
          (ω i).eval (-z i) * (σ b j * (z j - z i)⁻¹) := by
        intro j hj
        rw [hωd i j (by simpa using hj)]; ring
      rw [Finset.sum_congr rfl this]
      ring
    have h3 : (Wr (oneSubDeriv b f)).eval (-z i) = σ b i * (ω i).eval (-z i) := by
      rw [hσ]; exact (div_mul_cancel₀ _ (hωi i)).symm
    rw [h2, h3] at h1
    have h4 : ∑ j, calogeroMoserMatrix z κ i j * σ b j = κ i * σ b i -
        ∑ j ∈ Finset.univ.erase i, σ b j * (z j - z i)⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · simp [calogeroMoserMatrix]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := by simpa using hj
        rw [calogeroMoserMatrix, of_apply, ite_eq_right hji.symm, ← neg_sub (z j) (z i), inv_neg];
          ring
    rw [h4]
    have h5 := hωi i
    apply mul_right_cancel₀ h5
    simp only [hκ]
    generalize (∑ j ∈ Finset.univ.erase i, σ b j * (z j - z i)⁻¹) = S at h1 ⊢
    field_simp
    linear_combination h1
  have hcomm : calogeroMoserMatrix z κ * diagonal z - diagonal z * calogeroMoserMatrix z κ =
      1 - onesMatrix := calogeroMoserMatrix_mul_diagonal_sub z κ hz
  have hnil : IsNilpotent (calogeroMoserMatrix z κ) := by
    apply isNilpotent_of_one _ z hz hcomm
    apply exists_pow_mulVec_one _ (fun i => C ((ω i).eval (-z i))⁻¹ * (Matrix.of fun a c : Fin p =>
      C (jets (-z i) f a c) - X * C (jets (-z i) f a (c + 1))).det)
    have hs : ∀ b i, (C ((ω i).eval (-z i))⁻¹ * (Matrix.of fun a c : Fin p =>
        C (jets (-z i) f a c) - X * C (jets (-z i) f a (c + 1))).det).eval b = σ b i := by
      intro b i
      rw [eval_mul, eval_C, ← coe_evalRingHom b, RingHom.map_det, hσ]
      simp only
      rw [wronskian_eval, jets_oneSubDeriv, div_eq_inv_mul, jetDet]
      congr 2
      ext a c
      simp [jetShift]; ring
    intro b i
    simp only [hs]
    exact hσeq b i
  refine ⟨κ, hcomm, hnil, fun b U hU => ?_⟩
  have hU' : U * (1 - b • calogeroMoserMatrix z κ) = 1 := mul_eq_one_comm.mp hU
  have hσU : ∀ i, σ b i = -b * ∑ j, U i j := by
    have h1 : (1 - b • calogeroMoserMatrix z κ) *ᵥ (σ b) = (-b) • (1 : Fin n → ℂ) := by
      ext i
      rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one]
      exact hσeq b i
    have h2 : σ b = U *ᵥ ((-b) • (1 : Fin n → ℂ)) := by
      rw [← h1, mulVec_mulVec, hU', one_mulVec]
    intro i
    rw [h2, mulVec_smul]
    simp [mulVec, dotProduct]
  have hWdp : Wr f = C c * detXAdd (diagonal z) := by
    rw [hW]
    congr 1
    apply Polynomial.funext
    intro u
    rw [detXAdd_eval, Matrix.smul_one_eq_diagonal, diagonal_add, det_diagonal, eval_prod]
    simp
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp (?_ : Wr f * _ = 0)).resolve_left hW0
  apply Polynomial.funext
  intro u
  rw [eval_mul, eval_zero, mul_eq_zero]
  by_cases hu : (Wr f).eval u = 0
  · exact Or.inl hu
  right
  have hz0 : ∀ j, u + z j ≠ 0 := by
    intro j h0
    apply hu
    rw [hWω j, eval_mul, eval_add, eval_X, eval_C, h0, zero_mul]
  have hdiag : u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z = diagonal fun j => u + z j := by
    rw [Matrix.smul_one_eq_diagonal, diagonal_add]
  have hdet : IsUnit (u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z).det := by
    rw [hdiag, det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hz0 j)
  have hLA : calogeroMoserMatrix z κ * (u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z) -
      (u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z) * calogeroMoserMatrix z κ =
        1 - onesMatrix := by
    rw [← hcomm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; abel
  have hinv : (u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z)⁻¹ =
      diagonal fun j => (u + z j)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hdiag, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (hz0 j)
  rw [eval_sub, hT b, eval_add, eval_finsetSum, eval_mul, eval_C, detXAdd_eval, ← add_sub_assoc,
    det_sub_smul_resolvent hLA hU, det_sub_mul_onesMatrix _ _ hdet, mul_smul_comm, entrySum_smul,
    hinv]
  have hω' : ∀ j, (ω j).eval u = (Wr f).eval u * (u + z j)⁻¹ := by
    intro j
    have := hz0 j
    rw [hWω j, eval_mul, eval_add, eval_X, eval_C]; field_simp
  have hbil : entrySum ((diagonal fun j => (u + z j)⁻¹) * U) = ∑ j, (u + z j)⁻¹ * ∑ k, U j k := by
    simp [entrySum, diagonal_mul, Finset.mul_sum]
  have hWu : (Wr f).eval u = c * (u • (1 : Matrix (Fin n) (Fin n) ℂ) + diagonal z).det := by
    rw [hWdp, eval_mul, eval_C, detXAdd_eval]
  rw [← mul_assoc, ← hWu, hbil, mul_sub, mul_one, sub_eq_zero]
  have : ∀ j ∈ Finset.univ, (C (σ b j) * ω j).eval u =
      -((Wr f).eval u * (b * ((u + z j)⁻¹ * ∑ k, U j k))) := by
    intro j _
    rw [eval_mul, eval_C, hω', hσU]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end SecantConjecture
