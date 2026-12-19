/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# Ghouila–Houri equicoloring criterion for total unimodularity

Proves Ghouila–Houri's theorem (`Matrix.isTotallyUnimodular_iff_equicoloring`): an integer matrix
`A : Matrix (Fin m) (Fin n) ℤ` is totally unimodular if and only if every subset of rows (resp.
columns) admits a `{-1, 1}`-signing whose column (resp. row) sums all lie in `{-1, 0, 1}`.
-/

open scoped BigOperators

namespace Matrix

private lemma mem_range_signType_iff_int (z : ℤ) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ z ∈ ({-1, 0, 1} : Set ℤ) := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma adjugate_mem_of_submatrix_det {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hmin : ∀ r c : Fin (k + 1),
      (B.submatrix c.succAbove r.succAbove).det ∈ ({-1, 0, 1} : Set ℤ))
    (r c : Fin (k + 1)) :
    B.adjugate r c ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [adjugate_apply, det_succ_row (B.updateRow c (Pi.single r 1)) c]
  have hterm : ∀ j : Fin (k + 1),
      (-1 : ℤ) ^ ((c : ℕ) + (j : ℕ)) * (B.updateRow c (Pi.single r 1)) c j *
          ((B.updateRow c (Pi.single r 1)).submatrix c.succAbove j.succAbove).det =
        if j = r then
          (-1 : ℤ) ^ ((c : ℕ) + (r : ℕ)) * (B.submatrix c.succAbove r.succAbove).det
        else 0 := fun j => by
    by_cases hj : j = r
    · subst hj
      simp only [↓reduceIte, updateRow_self, Pi.single_eq_same, mul_one]
      congr 2
      ext a b
      simp [submatrix_apply, updateRow_apply, c.succAbove_ne a]
    · simp [hj, updateRow_self]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hpow : (-1 : ℤ) ^ ((c : ℕ) + (r : ℕ)) = 1 ∨ (-1 : ℤ) ^ ((c : ℕ) + (r : ℕ)) = -1 :=
    neg_one_pow_eq_or ℤ ((c : ℕ) + (r : ℕ))
  rcases hmin r c with h | h | h
  · rcases hpow with hp | hp <;> simp [h, hp]
  · rcases hpow with hp | hp <;> simp [h, hp]
  · rw [Set.mem_singleton_iff] at h
    rcases hpow with hp | hp <;> simp [h, hp]

private lemma isTotallyUnimodular_of_row_equicoloring {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hrow : ∀ R : Finset (Fin m), ∃ s : R → ℤ,
      (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
        ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ)) :
    A.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f g
    cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k' =>
      set B : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := A.submatrix f g
      by_cases hf : Function.Injective f
      swap
      · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
        have hrow_eq : B i₁ = B i₂ := by ext j; simp [B, hfeq]
        rw [det_zero_of_row_eq hne hrow_eq]
        exact ⟨0, by simp⟩
      by_cases hg : Function.Injective g
      swap
      · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
        have hcol_eq : ∀ i, B i j₁ = B i j₂ := fun i => by simp [B, hgeq]
        rw [det_zero_of_column_eq hne hcol_eq]
        exact ⟨0, by simp⟩
      by_cases hdet0 : B.det = 0
      · rw [hdet0]; exact ⟨0, by simp⟩
      have hmin : ∀ r c : Fin (k' + 1),
          (B.submatrix c.succAbove r.succAbove).det ∈ ({-1, 0, 1} : Set ℤ) := by
        intro r c
        have hsub : B.submatrix c.succAbove r.succAbove =
            A.submatrix (f ∘ c.succAbove) (g ∘ r.succAbove) := by
          ext a b; rfl
        rw [hsub]
        exact (mem_range_signType_iff_int _).mp (ih k' (Nat.lt_succ_self k') _ _)
      have hadj : ∀ r c : Fin (k' + 1), B.adjugate r c ∈ ({-1, 0, 1} : Set ℤ) :=
        adjugate_mem_of_submatrix_det B hmin
      let c : Fin (k' + 1) → ℤ := fun i => B.adjugate 0 i
      have hc_mem : ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ) := fun i => hadj 0 i
      have hc_mul : ∀ j : Fin (k' + 1), ∑ i : Fin (k' + 1), c i * B i j =
          if j = 0 then B.det else 0 := fun j => by
        have h1 := congr_fun (congr_fun (adjugate_mul B) 0) j
        simpa [c, Matrix.mul_apply, Matrix.one_apply, eq_comm] using h1
      have hc_ne0 : ∃ i₀ : Fin (k' + 1), c i₀ ≠ 0 := by
        by_contra h
        push Not at h
        have h0 : ∑ i : Fin (k' + 1), c i * B i 0 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [h i]
        have hdet := hc_mul 0
        simp only [↓reduceIte] at hdet
        exact hdet0 (hdet.symm.trans h0)
      let R : Finset (Fin m) := (Finset.univ.filter fun i : Fin (k' + 1) => c i ≠ 0).image f
      obtain ⟨s, hs_mem, hs_sum⟩ := hrow R
      let s' : Fin (k' + 1) → ℤ := fun i =>
        if h : c i ≠ 0 then
          s ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
        else 0
      have hs'_sum : ∀ j : Fin (k' + 1),
          (∑ i : Fin (k' + 1), s' i * B i j) ∈ ({-1, 0, 1} : Set ℤ) := by
        intro j
        have hbij : ∑ i : Fin (k' + 1), s' i * B i j = ∑ r : R, s r * A r.1 (g j) := by
          rw [← Finset.sum_filter_ne_zero (s := Finset.univ)]
          have hsub : Finset.univ.filter (fun i : Fin (k' + 1) => s' i * B i j ≠ 0) ⊆
              Finset.univ.filter (fun i : Fin (k' + 1) => c i ≠ 0) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ _, fun hci => ?_⟩
            apply hi.2
            simp [s', hci]
          rw [Finset.sum_subset hsub (fun i _ hni => by
            by_contra hne0
            exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))]
          refine Finset.sum_bij (fun i hi =>
              ⟨f i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => hf (congr_arg Subtype.val h))
            (fun ⟨r, hr⟩ _ => by
              rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
              exact ⟨i, hi, rfl⟩)
            (fun i hi => by
              have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
              simp [s', B, hci])
        rw [hbij]
        exact hs_sum (g j)
      have hs'_modeq : ∀ i, s' i ≡ c i [ZMOD 2] := fun i => by
        by_cases hci : c i = 0
        · simp [s', hci]
        · have hs1 : s' i ∈ ({-1, 1} : Set ℤ) := by
            simp only [s', hci, ne_eq, not_false_eq_true, ↓reduceDIte]
            exact hs_mem _
          have hc1 : c i ∈ ({-1, 1} : Set ℤ) := by
            rcases hc_mem i with h | h | h
            · exact Or.inl h
            · exact absurd h hci
            · exact Or.inr h
          rcases hs1 with h1 | h1 <;> rcases hc1 with h2 | h2
          all_goals
            try rw [Set.mem_singleton_iff] at h1
            try rw [Set.mem_singleton_iff] at h2
            simp [h1, h2, Int.ModEq]
      have hs'_zero : ∀ j : Fin (k' + 1), j ≠ 0 → ∑ i : Fin (k' + 1), s' i * B i j = 0 := by
        intro j hj0
        have heven : ∑ i : Fin (k' + 1), s' i * B i j ≡ 0 [ZMOD 2] := by
          have hsum_mod : ∀ u : Finset (Fin (k' + 1)),
              ∑ i ∈ u, s' i * B i j ≡ ∑ i ∈ u, c i * B i j [ZMOD 2] := fun u => by
            induction u using Finset.induction_on with
            | empty => simp
            | @insert a u ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact ((hs'_modeq a).mul_right (B a j)).add ih
          have hmod := hsum_mod Finset.univ
          simp only [hc_mul j, hj0, ↓reduceIte] at hmod
          exact hmod
        rcases hs'_sum j with h | h | h
        · exfalso; rw [h] at heven; revert heven; decide
        · exact h
        · exfalso; rw [h] at heven; revert heven; decide
      have hs'_0_ne : ∑ i : Fin (k' + 1), s' i * B i 0 ≠ 0 := by
        intro h0
        have hall : s' ᵥ* B = 0 := by
          ext j
          by_cases hj : j = 0
          · subst hj; simpa [vecMul, dotProduct] using h0
          · simpa [vecMul, dotProduct] using hs'_zero j hj
        have hdet_s' : B.det • s' = 0 := by
          calc B.det • s' = s' ᵥ* (B.det • (1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ)) := by
                rw [vecMul_smul, vecMul_one]
            _ = s' ᵥ* (B * B.adjugate) := by rw [mul_adjugate]
            _ = (s' ᵥ* B) ᵥ* B.adjugate := by rw [vecMul_vecMul]
            _ = 0 := by rw [hall, zero_vecMul]
        obtain ⟨i₀, hi₀⟩ := hc_ne0
        have hi₀_mem := congr_fun hdet_s' i₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi₀_mem
        rcases mul_eq_zero.mp hi₀_mem with h | h
        · exact hdet0 h
        · have hs1 : s' i₀ ∈ ({-1, 1} : Set ℤ) := by
            simp only [s', hi₀, ne_eq, not_false_eq_true, ↓reduceDIte]; exact hs_mem _
          rcases hs1 with h1 | h1
          · rw [h1] at h; omega
          · rw [Set.mem_singleton_iff] at h1; rw [h1] at h; omega
      set a₀ : ℤ := ∑ i : Fin (k' + 1), s' i * B i 0
      have ha₀ : a₀ = 1 ∨ a₀ = -1 := by
        rcases hs'_sum 0 with h | h | h
        · exact Or.inr h
        · exact absurd h hs'_0_ne
        · exact Or.inl h
      have hvec : s' ᵥ* B = a₀ • Pi.single 0 (1 : ℤ) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp [a₀, vecMul, dotProduct]
        · simp [vecMul, dotProduct, hs'_zero j hj, hj]
      have hmul_adj : B.det • s' = a₀ • c := by
        calc B.det • s' = s' ᵥ* (B.det • (1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ)) := by
              rw [vecMul_smul, vecMul_one]
          _ = s' ᵥ* (B * B.adjugate) := by rw [mul_adjugate]
          _ = (s' ᵥ* B) ᵥ* B.adjugate := by rw [vecMul_vecMul]
          _ = (a₀ • Pi.single (0 : Fin (k' + 1)) (1 : ℤ)) ᵥ* B.adjugate := by rw [hvec]
          _ = a₀ • c := by
              rw [smul_vecMul]
              ext i
              simp [c]
      obtain ⟨i₀, hi₀⟩ := hc_ne0
      have hcoord := congr_fun hmul_adj i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hcoord
      have hs1 : s' i₀ ∈ ({-1, 1} : Set ℤ) := by
        simp only [s', hi₀, ne_eq, not_false_eq_true, ↓reduceDIte]; exact hs_mem _
      have hc1 : c i₀ ∈ ({-1, 1} : Set ℤ) := by
        rcases hc_mem i₀ with h | h | h
        · exact Or.inl h
        · exact absurd h hi₀
        · exact Or.inr h
      have hdet_mem : B.det ∈ ({-1, 0, 1} : Set ℤ) := by
        rcases ha₀ with ha | ha <;> rcases hs1 with hs | hs <;> rcases hc1 with hc | hc
        all_goals
          try rw [Set.mem_singleton_iff] at hs
          try rw [Set.mem_singleton_iff] at hc
          rw [ha, hs, hc] at hcoord
          have hdet1 : B.det = 1 ∨ B.det = -1 := by omega
          rcases hdet1 with h | h <;> simp [h]
      exact (mem_range_signType_iff_int _).mpr hdet_mem

private lemma exists_submatrix_det_ne_zero_of_ker_eq_bot {m n : ℕ}
    (R : Finset (Fin m)) (M : Matrix R (Fin n) ℤ) (F : Finset R) (J : Finset (Fin n))
    (hker : LinearMap.ker
      ({ toFun := fun d j => ∑ i : F, d i * (M i.1 j.1 : ℚ)
         map_add' := fun d₁ d₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun a d => by ext j; simp [mul_assoc, Finset.mul_sum] } :
        (F → ℚ) →ₗ[ℚ] (J → ℚ)) = ⊥) :
    ∃ g : F → J, (Matrix.of (fun r c : F => (M c.1 (g r).1 : ℚ))).det ≠ 0 := by
  classical
  let L : (F → ℚ) →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun d j => ∑ i : F, d i * (M i.1 j.1 : ℚ)
      map_add' := fun d₁ d₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a d => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hLker : LinearMap.ker L = ⊥ := hker
  let v : J → (F → ℚ) := fun j i => (M i.1 j.1 : ℚ)
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ0, hle⟩ := (Submodule.span ℚ (Set.range v)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr hlt)
    let d : F → ℚ := fun i => φ (Pi.single i 1)
    have hd0 : d ≠ 0 := by
      intro hd
      apply hφ0
      exact LinearMap.ext fun w => by
        have hw : w = ∑ i : F, w i • Pi.single i (1 : ℚ) := by
          ext i'; simp [Finset.sum_apply, Pi.single_apply]
        rw [hw, map_sum]
        simp [d, congr_fun hd]
    have hd_ker : d ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      ext j
      have hvj : v j = ∑ i : F, (v j i) • Pi.single i (1 : ℚ) := by
        ext i'; simp [Finset.sum_apply, Pi.single_apply]
      have hφvj : φ (v j) = 0 := hle (Submodule.subset_span ⟨j, rfl⟩)
      rw [hvj, map_sum] at hφvj
      simpa [L, d, v, mul_comm] using hφvj
    rw [hLker, Submodule.mem_bot] at hd_ker
    exact hd0 hd_ker
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℚ v
  have hsp_top : Submodule.span ℚ (Set.range (v ∘ a)) = ⊤ := ha_span.trans hspan
  have hfin : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ ℚ (F → ℚ) := Module.Basis.mk ha_li (le_of_eq hsp_top.symm)
  have hcard : Fintype.card F = Fintype.card κ := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1
  let e : F ≃ κ := Fintype.equivOfCardEq hcard
  let g : F → J := a ∘ e
  have hli_g : LinearIndependent ℚ (v ∘ g) := ha_li.comp e e.injective
  refine ⟨g, ?_⟩
  let B : Matrix F F ℚ := Matrix.of fun r c => (M c.1 (g r).1 : ℚ)
  have hBT_inj : Function.Injective Bᵀ.mulVec := by
    intro u₁ u₂ huv
    suffices h : u₁ - u₂ = 0 from sub_eq_zero.mp h
    have h0 := linearIndependent_iff'.mp hli_g Finset.univ (u₁ - u₂) ?_
    · exact funext fun r => h0 r (Finset.mem_univ r)
    · ext c
      have h1 := sub_eq_zero.mpr (congr_fun huv c)
      simpa [B, mulVec, dotProduct, v, mul_comm, sub_mul, Finset.sum_sub_distrib] using h1
  have hBT_det : Bᵀ.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hu0 (hBT_inj (hu.trans (mulVec_zero Bᵀ).symm))
  rwa [det_transpose] at hBT_det

private lemma row_equicoloring_of_isTotallyUnimodular {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : A.IsTotallyUnimodular) :
    ∀ R : Finset (Fin m), ∃ s : R → ℤ,
      (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
        ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  intro R
  let M : Matrix R (Fin n) ℤ := A.submatrix Subtype.val id
  have hM : M.IsTotallyUnimodular := hA.submatrix Subtype.val id
  let b : Fin n → ℚ := fun j => (∑ i : R, (M i j : ℚ)) / 2
  let Valid (x : R → ℚ) : Prop :=
    (∀ i : R, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ j : Fin n, (⌊b j⌋ : ℚ) ≤ (∑ i : R, x i * (M i j : ℚ)) ∧
        (∑ i : R, x i * (M i j : ℚ)) ≤ (⌈b j⌉ : ℚ)
  let fracSet (x : R → ℚ) : Finset R := Finset.univ.filter fun i => 0 < x i ∧ x i < 1
  let tightSet (x : R → ℚ) : Finset (Fin n) := Finset.univ.filter fun j =>
    (∑ i : R, x i * (M i j : ℚ)) = ⌊b j⌋ ∨ (∑ i : R, x i * (M i j : ℚ)) = ⌈b j⌉
  let potential (x : R → ℚ) : ℕ :=
    (fracSet x).card * (n + 1) + (n - (tightSet x).card)
  have hstep : ∀ (N : ℕ) (x : R → ℚ), Valid x → potential x ≤ N →
      ∃ x' : R → ℚ, Valid x' ∧ fracSet x' = ∅ := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro x hx hN
      by_cases hF : fracSet x = ∅
      · exact ⟨x, hx, hF⟩
      · have hF_ne : (fracSet x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
        let F := fracSet x
        let J := tightSet x
        let L : (F → ℚ) →ₗ[ℚ] (J → ℚ) :=
          { toFun := fun d j => ∑ i : F, d i * (M i.1 j.1 : ℚ)
            map_add' := fun d₁ d₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun a d => by ext j; simp [mul_assoc, Finset.mul_sum] }
        by_cases hker : LinearMap.ker L = ⊥
        · exfalso
          obtain ⟨g, hgdet⟩ := exists_submatrix_det_ne_zero_of_ker_eq_bot R M F J hker
          let B_int : Matrix F F ℤ := Matrix.of fun r c => M c.1 (g r).1
          have hB_tu : B_int.IsTotallyUnimodular :=
            (hM.submatrix (fun c : F => c.1) (fun r : F => (g r).1)).transpose
          have hB_det_mem : B_int.det ∈ ({-1, 0, 1} : Set ℤ) := by
            have := (isTotallyUnimodular_iff_fintype B_int).mp hB_tu F id id
            exact (mem_range_signType_iff_int _).mp (by simpa using this)
          have hB_cast : (Matrix.of fun r c : F => (M c.1 (g r).1 : ℚ)) =
              B_int.map (Int.castRingHom ℚ) := by
            ext r c; rfl
          have hB_det0 : B_int.det ≠ 0 := by
            intro h0
            apply hgdet
            rw [hB_cast]
            erw [← RingHom.map_det]
            simp [h0]
          have hB_unit : IsUnit B_int := by
            rw [isUnit_iff_isUnit_det]
            rcases hB_det_mem with h | h | h
            · rw [h]; exact isUnit_one.neg
            · exact absurd h hB_det0
            · rw [h]; exact isUnit_one
          let rhs : F → ℤ := fun r =>
            (if (∑ i : R, x i * (M i (g r).1 : ℚ)) = ⌊b (g r).1⌋
              then ⌊b (g r).1⌋ else ⌈b (g r).1⌉) -
              ∑ i ∈ Finset.univ \ F, (if x i = 1 then 1 else 0) * M i (g r).1
          have hrhs_eq : ∀ r : F,
              ∑ i : F, x i.1 * (B_int r i : ℚ) = (rhs r : ℚ) := fun r => by
            have hgr : (g r).1 ∈ J := (g r).2
            have htight : (∑ i : R, x i * (M i (g r).1 : ℚ)) = ⌊b (g r).1⌋ ∨
                (∑ i : R, x i * (M i (g r).1 : ℚ)) = ⌈b (g r).1⌉ :=
              (Finset.mem_filter.mp hgr).2
            have hsum_split : ∑ i : R, x i * (M i (g r).1 : ℚ) =
                (∑ i : F, x i.1 * (M i.1 (g r).1 : ℚ)) +
                  ∑ i ∈ Finset.univ \ F, x i * (M i (g r).1 : ℚ) := by
              rw [← Finset.sum_sdiff (Finset.subset_univ F), add_comm]
              congr 1
              exact (Finset.sum_attach (s := F) (f := fun i => x i * (M i (g r).1 : ℚ))).symm
            have hnonF : ∑ i ∈ Finset.univ \ F, x i * (M i (g r).1 : ℚ) =
                ((∑ i ∈ Finset.univ \ F,
                  (if x i = 1 then (1 : ℤ) else 0) * M i (g r).1 : ℤ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun i hi => ?_
              have hni : i ∉ F := (Finset.mem_sdiff.mp hi).2
              have hxi := hx.1 i
              have h01 : x i = 0 ∨ x i = 1 := by
                simp only [F, fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                  not_lt] at hni
                by_cases h0 : x i = 0
                · exact Or.inl h0
                · exact Or.inr (le_antisymm hxi.2 (hni (lt_of_le_of_ne hxi.1 (Ne.symm h0))))
              rcases h01 with h0 | h1
              · simp [h0]
              · simp [h1]
            have hlhs : (∑ i : R, x i * (M i (g r).1 : ℚ)) =
                ((if (∑ i : R, x i * (M i (g r).1 : ℚ)) = ⌊b (g r).1⌋
                  then ⌊b (g r).1⌋ else ⌈b (g r).1⌉ : ℤ) : ℚ) := by
              split_ifs with hc
              · exact hc
              · rcases htight with h | h
                · exact absurd h hc
                · exact h
            simp only [rhs, Int.cast_sub, B_int, Matrix.of_apply]
            rw [eq_sub_iff_add_eq, ← hnonF, ← hsum_split]
            conv_lhs => rw [hlhs]
          have hxF : ∀ i : F, x i.1 = ((B_int⁻¹ *ᵥ rhs) i : ℚ) := fun i => by
            have hmul : B_int.map (Int.castRingHom ℚ) *ᵥ (fun i : F => x i.1) =
                fun r : F => (rhs r : ℚ) := funext fun r => by
              simp only [mulVec, dotProduct, Matrix.map_apply]
              conv_lhs =>
                arg 2; ext j; rw [mul_comm]
                change x j.1 * (B_int r j : ℚ)
              exact hrhs_eq r
            have hinv : (B_int⁻¹).map (Int.castRingHom ℚ) * B_int.map (Int.castRingHom ℚ) = 1 := by
              have hmul_mat :
                  (B_int⁻¹).map (Int.castRingHom ℚ) * B_int.map (Int.castRingHom ℚ) =
                    (B_int⁻¹ * B_int).map (Int.castRingHom ℚ) := by
                ext i j
                erw [← RingHom.map_matrix_mul]
                rfl
              rw [hmul_mat, nonsing_inv_mul _ ((isUnit_iff_isUnit_det (A := B_int)).mp hB_unit),
                Matrix.map_one (Int.castRingHom ℚ) rfl rfl]
            have hres := congr_arg ((B_int⁻¹).map (Int.castRingHom ℚ)).mulVec hmul
            rw [mulVec_mulVec, hinv, one_mulVec] at hres
            have hi := congr_fun hres i
            simpa [mulVec, dotProduct, RingHom.map_matrix_mul, Matrix.map_apply] using hi
          obtain ⟨i₀, hi₀⟩ := hF_ne
          have hfrac := (Finset.mem_filter.mp hi₀).2
          rw [hxF ⟨i₀, hi₀⟩] at hfrac
          have h0lt : (0 : ℤ) < (B_int⁻¹ *ᵥ rhs) ⟨i₀, hi₀⟩ := by exact_mod_cast hfrac.1
          have hlt1 : (B_int⁻¹ *ᵥ rhs) ⟨i₀, hi₀⟩ < (1 : ℤ) := by exact_mod_cast hfrac.2
          omega
        · change L.ker ≠ ⊥ at hker
          rw [Submodule.ne_bot_iff] at hker
          obtain ⟨d, hd_ker, hd0⟩ := hker
          rw [LinearMap.mem_ker] at hd_ker
          let d' : R → ℚ := fun i => if hi : i ∈ F then d ⟨i, hi⟩ else 0
          have hd'J : ∀ j ∈ J, ∑ i : R, d' i * (M i j : ℚ) = 0 := fun j hj => by
            have h1 := congr_fun hd_ker ⟨j, hj⟩
            rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hni => by simp [d', hni])]
            rw [← Finset.sum_attach (s := F) (f := fun i => d' i * (M i j : ℚ))]
            simpa [L, d'] using h1
          have hd'0 : ∃ i₀ : R, d' i₀ ≠ 0 := by
            by_contra h
            push Not at h
            apply hd0
            ext ⟨i, hi⟩
            simpa [d', hi] using h i
          -- Take the least positive step along d' that hits a coordinate or sum bound.
          have hstep_pos : ∃ t : ℚ, 0 < t ∧ Valid (fun i => x i + t * d' i) ∧
              ((∃ i ∈ F, x i + t * d' i = 0 ∨ x i + t * d' i = 1) ∨
                (∃ j ∉ J, (∑ i : R, (x i + t * d' i) * (M i j : ℚ)) = ⌊b j⌋ ∨
                  (∑ i : R, (x i + t * d' i) * (M i j : ℚ)) = ⌈b j⌉)) := by
            -- Build candidate step sizes from all active-able constraints.
            let cands : Finset ℚ :=
              (F.image fun i => if 0 < d' i then (1 - x i) / d' i
                else if d' i < 0 then x i / (-d' i) else 0) ∪
              ((Finset.univ \ J).image fun j =>
                let s := ∑ i : R, d' i * (M i j : ℚ)
                if 0 < s then (⌈b j⌉ - ∑ i : R, x i * (M i j : ℚ)) / s
                else if s < 0 then (∑ i : R, x i * (M i j : ℚ) - ⌊b j⌋) / (-s) else 0)
            let posCands : Finset ℚ := cands.filter (0 < ·)
            have hpos_ne : posCands.Nonempty := by
              obtain ⟨i₀, hi₀⟩ := hd'0
              have hi₀F : i₀ ∈ F := by
                by_contra hni
                exact hi₀ (by simp [d', hni])
              have hx01 := (Finset.mem_filter.mp hi₀F).2
              rcases lt_trichotomy (d' i₀) 0 with hlt | heq | hgt
              · refine ⟨x i₀ / (-d' i₀), Finset.mem_filter.mpr ⟨Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨i₀, hi₀F, ?_⟩), div_pos hx01.1 (neg_pos.mpr hlt)⟩⟩
                simp [hlt, not_lt.mpr hlt.le]
              · exact absurd heq hi₀
              · refine ⟨(1 - x i₀) / d' i₀, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨i₀, hi₀F, ?_⟩), div_pos (sub_pos.mpr hx01.2) hgt⟩⟩
                simp [hgt]
            obtain ⟨t, ht_mem, ht_min⟩ := posCands.exists_min_image id hpos_ne
            have ht_pos : 0 < t := (Finset.mem_filter.mp ht_mem).2
            have ht_le_cand : ∀ q ∈ cands, 0 < q → t ≤ q := fun q hq hq0 =>
              ht_min q (Finset.mem_filter.mpr ⟨hq, hq0⟩)
            have hvalid' : Valid (fun i => x i + t * d' i) := by
              refine ⟨fun i => ?_, fun j => ?_⟩
              · by_cases hi : i ∈ F
                · have hx01 := (Finset.mem_filter.mp hi).2
                  rcases lt_trichotomy (d' i) 0 with hlt | heq | hgt
                  · have hle : t ≤ x i / (-d' i) := by
                      apply ht_le_cand
                      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, by
                          simp [hlt, not_lt.mpr hlt.le]⟩)
                      · exact div_pos hx01.1 (neg_pos.mpr hlt)
                    have h1 : t * (-d' i) ≤ x i := (le_div_iff₀ (neg_pos.mpr hlt)).mp hle
                    constructor <;> nlinarith
                  · dsimp only; rw [heq, mul_zero, add_zero]; exact ⟨hx01.1.le, hx01.2.le⟩
                  · have hle : t ≤ (1 - x i) / d' i := by
                      apply ht_le_cand
                      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, by simp [hgt]⟩)
                      · exact div_pos (sub_pos.mpr hx01.2) hgt
                    have h1 : t * d' i ≤ 1 - x i := (le_div_iff₀ hgt).mp hle
                    constructor <;> nlinarith
                · have hdi : d' i = 0 := by simp [d', hi]
                  simp only [hdi, mul_zero, add_zero]; exact hx.1 i
              · have hsum_lin : ∑ i : R, (x i + t * d' i) * (M i j : ℚ) =
                    (∑ i : R, x i * (M i j : ℚ)) + t * ∑ i : R, d' i * (M i j : ℚ) := by
                  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
                rw [hsum_lin]
                by_cases hj : j ∈ J
                · rw [hd'J j hj, mul_zero, add_zero]
                  exact hx.2 j
                · have hnot : (∑ i : R, x i * (M i j : ℚ)) ≠ ⌊b j⌋ ∧
                      (∑ i : R, x i * (M i j : ℚ)) ≠ ⌈b j⌉ := by
                    simp only [J, tightSet, Finset.mem_filter, Finset.mem_univ, true_and,
                      not_or] at hj
                    exact hj
                  have hlt_lo : (⌊b j⌋ : ℚ) < ∑ i : R, x i * (M i j : ℚ) :=
                    lt_of_le_of_ne (hx.2 j).1 hnot.1.symm
                  have hlt_hi : ∑ i : R, x i * (M i j : ℚ) < (⌈b j⌉ : ℚ) :=
                    lt_of_le_of_ne (hx.2 j).2 hnot.2
                  set s := ∑ i : R, d' i * (M i j : ℚ)
                  have hj_mem : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
                  rcases lt_trichotomy s 0 with hlt | heq | hgt
                  · have hle : t ≤ (∑ i : R, x i * (M i j : ℚ) - ⌊b j⌋) / (-s) := by
                      apply ht_le_cand
                      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj_mem, by
                          dsimp only
                          split_ifs with h1
                          · exact absurd h1 hlt.asymm
                          · rfl⟩)
                      · exact div_pos (sub_pos.mpr hlt_lo) (neg_pos.mpr hlt)
                    have h1 : t * (-s) ≤ ∑ i : R, x i * (M i j : ℚ) - ⌊b j⌋ :=
                      (le_div_iff₀ (neg_pos.mpr hlt)).mp hle
                    constructor <;> nlinarith
                  · rw [heq, mul_zero, add_zero]; exact hx.2 j
                  · have hle : t ≤ (⌈b j⌉ - ∑ i : R, x i * (M i j : ℚ)) / s := by
                      apply ht_le_cand
                      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj_mem, by
                          dsimp only
                          split_ifs with h1
                          · rfl
                          · exact absurd hgt h1⟩)
                      · exact div_pos (sub_pos.mpr hlt_hi) hgt
                    have h1 : t * s ≤ ⌈b j⌉ - ∑ i : R, x i * (M i j : ℚ) :=
                      (le_div_iff₀ hgt).mp hle
                    constructor <;> nlinarith
            refine ⟨t, ht_pos, hvalid', ?_⟩
            have hmem := (Finset.mem_filter.mp ht_mem).1
            rcases Finset.mem_union.mp hmem with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨i, hi, hi_eq⟩
              refine Or.inl ⟨i, hi, ?_⟩
              split_ifs at hi_eq with hgt hlt
              · rw [← hi_eq, div_mul_cancel₀ _ hgt.ne']
                exact Or.inr (by ring)
              · rw [← hi_eq]
                have hneg : d' i ≠ 0 := hlt.ne
                left
                field_simp
                ring
              · exfalso; rw [← hi_eq] at ht_pos; exact lt_irrefl 0 ht_pos
            · rcases Finset.mem_image.mp hR with ⟨j, hj, hj_eq⟩
              have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
              refine Or.inr ⟨j, hjJ, ?_⟩
              have hsum_lin : ∑ i : R, (x i + t * d' i) * (M i j : ℚ) =
                  (∑ i : R, x i * (M i j : ℚ)) + t * ∑ i : R, d' i * (M i j : ℚ) := by
                simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              rw [hsum_lin]
              dsimp only at hj_eq
              split_ifs at hj_eq with hgt hlt
              · rw [← hj_eq, div_mul_cancel₀ _ hgt.ne']
                exact Or.inr (by ring)
              · rw [← hj_eq]
                left
                have hne0 : (∑ i : R, d' i * (M i j : ℚ)) ≠ 0 := hlt.ne
                field_simp
                ring
              · exfalso; rw [← hj_eq] at ht_pos; exact lt_irrefl 0 ht_pos
          obtain ⟨t, _, hvalid', hhit⟩ := hstep_pos
          let x' : R → ℚ := fun i => x i + t * d' i
          have hF_sub : fracSet x' ⊆ F := by
            intro i hi
            rw [Finset.mem_filter] at hi
            by_contra hni
            have hdi : d' i = 0 := by simp [d', hni]
            have : x' i = x i := by simp [x', hdi]
            rw [this] at hi
            exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩)
          have hJ_sub : J ⊆ tightSet x' := by
            intro j hj
            simp only [J, tightSet, Finset.mem_filter] at hj
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hsum_lin : ∑ i : R, x' i * (M i j : ℚ) =
                (∑ i : R, x i * (M i j : ℚ)) + t * ∑ i : R, d' i * (M i j : ℚ) := by
              simp_rw [x', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [hsum_lin, hd'J j (Finset.mem_filter.mpr hj), mul_zero, add_zero]
            exact hj.2
          have hpot_lt : potential x' < potential x := by
            rcases hhit with ⟨i, hiF, hi01⟩ | ⟨j, hjJ, hj01⟩
            · have hi_nmem : i ∉ fracSet x' := by
                simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
                rcases hi01 with h0 | h1
                · intro hgt; exfalso; exact hgt.ne' h0
                · intro _; exact h1.ge
              have hcard_lt : (fracSet x').card < F.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hF_sub, fun heq => hi_nmem (heq ▸ hiF)⟩)
              have hJ_le : (tightSet x').card ≤ n := by
                simpa using Finset.card_le_univ (tightSet x')
              have hJ_le2 : J.card ≤ n := by simpa using Finset.card_le_univ J
              have hmul : ((fracSet x').card + 1) * (n + 1) ≤ (fracSet x).card * (n + 1) :=
                Nat.mul_le_mul_right _ hcard_lt
              have hadd : ((fracSet x').card + 1) * (n + 1) =
                  (fracSet x').card * (n + 1) + (n + 1) := by ring
              dsimp only [potential]
              omega
            · have hj_mem : j ∈ tightSet x' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj01⟩
              have hcard_lt : J.card < (tightSet x').card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hJ_sub, fun heq => hjJ (heq.symm ▸ hj_mem)⟩)
              have hF_le : (fracSet x').card ≤ (fracSet x).card := Finset.card_le_card hF_sub
              have hJ_le : (tightSet x').card ≤ n := by
                simpa using Finset.card_le_univ (tightSet x')
              have hmul : (fracSet x').card * (n + 1) ≤ (fracSet x).card * (n + 1) :=
                Nat.mul_le_mul_right _ hF_le
              dsimp only [potential]
              change (fracSet x').card * (n + 1) + (n - (tightSet x').card) <
                (fracSet x).card * (n + 1) + (n - J.card)
              omega
          exact ih (potential x') (lt_of_lt_of_le hpot_lt hN) x' hvalid' le_rfl
  let x₀ : R → ℚ := fun _ => 1 / 2
  have hx₀ : Valid x₀ := by
    refine ⟨fun _ => by norm_num, fun j => ?_⟩
    have hsum : ∑ i : R, x₀ i * (M i j : ℚ) = b j := by
      simp only [x₀, b, ← Finset.mul_sum]; ring
    rw [hsum]
    exact ⟨Int.floor_le (b j), Int.le_ceil (b j)⟩
  obtain ⟨x, hx, hF⟩ := hstep (potential x₀) x₀ hx₀ le_rfl
  have hx01 : ∀ i : R, x i = 0 ∨ x i = 1 := fun i => by
    have hni : i ∉ fracSet x := by rw [hF]; exact Finset.notMem_empty i
    simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hni
    by_cases h0 : x i = 0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm (hx.1 i).2 (hni (lt_of_le_of_ne (hx.1 i).1 (Ne.symm h0))))
  let s : R → ℤ := fun i => if x i = 1 then 1 else -1
  refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, fun j => ?_⟩
  have hs_eq : (∑ i : R, (s i : ℚ) * (M i j : ℚ)) =
      2 * (∑ i : R, x i * (M i j : ℚ) - b j) := by
    have h1 : ∀ i : R, (s i : ℚ) = 2 * x i - 1 := fun i => by
      rcases hx01 i with h0 | h1
      · simp [s, h0]
      · simp [s, h1]; norm_num
    simp_rw [h1, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, one_mul, b]
    ring
  have hbound : -1 ≤ ∑ i : R, s i * A i j ∧ ∑ i : R, s i * A i j ≤ 1 := by
    have hq1 : (-2 : ℚ) < ∑ i : R, (s i : ℚ) * (M i j : ℚ) := by
      rw [hs_eq]
      have hfloor := (hx.2 j).1
      have hsub : b j - 1 < ⌊b j⌋ := Int.sub_one_lt_floor (b j)
      linarith
    have hq2 : ∑ i : R, (s i : ℚ) * (M i j : ℚ) < (2 : ℚ) := by
      rw [hs_eq]
      have hceil := (hx.2 j).2
      have hadd : (⌈b j⌉ : ℚ) < b j + 1 := Int.ceil_lt_add_one (b j)
      linarith
    have hcast : ((∑ i : R, s i * A i j : ℤ) : ℚ) = ∑ i : R, (s i : ℚ) * (M i j : ℚ) := by
      simp [M]
    have hz1 : (-2 : ℤ) < ∑ i : R, s i * A i j := by exact_mod_cast (hcast ▸ hq1)
    have hz2 : ∑ i : R, s i * A i j < (2 : ℤ) := by exact_mod_cast (hcast ▸ hq2)
    omega
  rcases hbound with ⟨h1, h2⟩
  have hcases : ∑ i : R, s i * A i j = -1 ∨ ∑ i : R, s i * A i j = 0 ∨
      ∑ i : R, s i * A i j = 1 := by omega
  rcases hcases with h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

/-- **Ghouila–Houri equicoloring criterion.** For an integer matrix, total unimodularity,
row equicoloring, and column equicoloring are equivalent. Each subset admits a signing
by `{-1, 1}` whose signed sums lie in `{-1, 0, 1}` simultaneously for all columns or rows,
respectively. Zero dimensions and empty subsets are included.

Source: A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*,
Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences 254 (1962), 1192–1194,
https://gallica.bnf.fr/ark:/12148/bpt6k32062/f1250.item.
See also A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 19,
https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326,
and M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*,
Graduate Texts in Mathematics 271, Springer, 2014, Chapter 4,
https://doi.org/10.1007/978-3-319-11008-0. -/
public theorem isTotallyUnimodular_iff_equicoloring (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.IsTotallyUnimodular ↔
      ∀ R : Finset (Fin m), ∃ s : R → ℤ,
        (∀ i : R, s i ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ j : Fin n, (∑ i : R, s i * A i j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (A.IsTotallyUnimodular ↔
      ∀ K : Finset (Fin n), ∃ t : K → ℤ,
        (∀ j : K, t j ∈ ({-1, 1} : Set ℤ)) ∧
          ∀ i : Fin m, (∑ j : K, A i j * t j) ∈ ({-1, 0, 1} : Set ℤ)) := by
  refine ⟨⟨row_equicoloring_of_isTotallyUnimodular A,
    isTotallyUnimodular_of_row_equicoloring A⟩, ?_⟩
  rw [← transpose_isTotallyUnimodular_iff A]
  refine ⟨fun hT K => ?_, fun hcol => isTotallyUnimodular_of_row_equicoloring Aᵀ fun K => ?_⟩
  · obtain ⟨t, ht1, ht2⟩ := row_equicoloring_of_isTotallyUnimodular Aᵀ hT K
    exact ⟨t, ht1, fun i => by simpa [mul_comm] using ht2 i⟩
  · obtain ⟨t, ht1, ht2⟩ := hcol K
    exact ⟨t, ht1, fun i => by simpa [mul_comm] using ht2 i⟩

end Matrix
