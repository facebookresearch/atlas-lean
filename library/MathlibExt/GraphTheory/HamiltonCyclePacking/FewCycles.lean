/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MathlibExt.InformationTheory.BregmanPermanent
import MathlibExt.LinearAlgebra.Matrix.PermanentCounting
import MathlibExt.LinearAlgebra.Matrix.VanDerWaerden
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Regular digraphs have cycle covers with few cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The elements of `B` lie on different cycles of `σ`. -/
def OnDistinctCycles {V : Type*} (σ : Equiv.Perm V) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, σ.SameCycle x y → x = y

/- A permutation is determined by its values outside a set of elements on different cycles. -/
private theorem eq_of_eq_off_distinct {V : Type*} [Finite V] {σ σ' : Equiv.Perm V} {B : Finset V}
    (h : OnDistinctCycles σ B) (h' : OnDistinctCycles σ' B) (heq : ∀ x, x ∉ B → σ x = σ' x) :
    σ = σ' := by
  ext b
  by_cases hb : b ∉ B
  · exact heq b hb
  rw [not_not] at hb
  -- the predecessor of `σ b` under `σ'`
  obtain ⟨y, hy⟩ := σ'.surjective (σ b)
  have hyB : y ∈ B := by
    by_contra hyB
    rw [← heq y hyB] at hy
    exact hyB (σ.injective hy ▸ hb)
  -- follow the cycle of `b` until it returns
  have hpow : ∀ j : ℕ, (∀ i, 1 ≤ i → i ≤ j → (σ ^ i) b ∉ B) →
      σ'.SameCycle (σ b) ((σ ^ (j + 1)) b) := by
    intro j
    induction j with
    | zero => intro _; rw [zero_add, pow_one]
    | succ j ih =>
      intro hj
      have h1 := ih fun i hi hij => hj i hi (by omega)
      have h2 := hj (j + 1) (by omega) le_rfl
      refine h1.trans ⟨1, ?_⟩
      rw [zpow_one, ← heq _ h2, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hret : ∃ j : ℕ, (σ ^ (j + 1)) b ∈ B := by
    refine ⟨orderOf σ - 1, ?_⟩
    have h1 := orderOf_pos σ
    rw [Nat.sub_add_cancel h1, pow_orderOf_eq_one]
    exact hb
  classical
  have h1 := Nat.find_spec hret
  have h2 := hpow (Nat.find hret) fun i hi hij h3 =>
    Nat.find_min hret (m := i - 1) (by omega) (by rwa [Nat.sub_add_cancel hi])
  have h3 : (σ ^ (Nat.find hret + 1)) b = b :=
    (h b hb _ h1 ⟨(Nat.find hret + 1 : ℕ), by rw [zpow_natCast]⟩).symm
  rw [h3] at h2
  have h4 : σ'.SameCycle y b := Equiv.Perm.SameCycle.trans ⟨1, by rw [zpow_one, hy]⟩ h2
  rw [h' y hyB b hb h4] at hy
  exact hy.symm

private theorem factorial_rpow_mono {m r : ℕ} (hmr : m ≤ r) :
    (m.factorial : ℝ) ^ ((m : ℝ)⁻¹) ≤ (r.factorial : ℝ) ^ ((r : ℝ)⁻¹) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, inv_zero, Real.rpow_zero]
    exact Real.one_le_rpow (by exact_mod_cast r.factorial_pos) (by positivity)
  have hr : 0 < r := hm.trans_le hmr
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : m.factorial ^ r ≤ r.factorial ^ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmr
    have h1 : m.factorial * m ^ d ≤ (m + d).factorial :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) d)).trans
        Nat.factorial_mul_pow_le_factorial
    calc m.factorial ^ (m + d) = m.factorial ^ m * m.factorial ^ d := pow_add _ _ _
      _ ≤ m.factorial ^ m * (m ^ m) ^ d := by gcongr; exact Nat.factorial_le_pow m
      _ = (m.factorial * m ^ d) ^ m := by rw [mul_pow]; ring
      _ ≤ _ := Nat.pow_le_pow_left h1 m
  have h2 : ((m.factorial : ℝ) ^ ((m : ℝ)⁻¹)) ^ (m * r) ≤
      ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (m * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    push_cast
    rw [show (m : ℝ)⁻¹ * (m * r) = (r : ℕ) by field_simp,
      show (r : ℝ)⁻¹ * (m * r) = (m : ℕ) by field_simp, Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast key
  exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) h2

/- Counting permutations with prescribed values on `B` and sparse rows elsewhere. -/
private theorem card_perm_le_factorial {n r : ℕ} (S : Fin n → Finset (Fin n)) (hS : ∀ x, #(S x) ≤ r)
    (B : Finset (Fin n)) (hB : ∀ x ∈ B, #(S x) ≤ 1) :
    (#{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} : ℝ) ≤
      ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - #B) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if j ∈ S i then 1 else 0
  have h1 := InformationTheory.permanent_le_prod_factorial_rpow A fun i j => by
    simp only [A, Matrix.of_apply]; split_ifs <;> simp
  have hrow : ∀ i, ∑ j, A i j = #(S i) := fun i => by
    simp only [A, Matrix.of_apply]; rw [sum_boole]; simp
  simp only [hrow] at h1
  have h2 : (A.permanent : ℝ) = #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} := by
    have h3 := MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card (R := ℕ)
      fun j i : Fin n => j ∈ S i
    rw [← Matrix.permanent_transpose] at h3
    have h4 : A.permanent = #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} := by
      rw [Nat.cast_id] at h3
      refine Eq.trans (congrArg Matrix.permanent ?_) (h3.trans (by congr))
      ext i j
      simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h4
  rw [← h2]
  refine h1.trans ?_
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ B)]
  have h3 : ∏ x with x ∈ B, ((#(S x)).factorial : ℝ) ^ ((#(S x) : ℝ)⁻¹) ≤ 1 := by
    refine prod_le_one₀ (fun _ _ => by positivity) fun x hx => ?_
    have h4 := hB x (mem_filter.mp hx).2
    have h5 : (#(S x)).factorial = 1 := by
      interval_cases #(S x) <;> rfl
    rw [h5, Nat.cast_one, Real.one_rpow]
  have h4 : ∏ x with x ∉ B, ((#(S x)).factorial : ℝ) ^ ((#(S x) : ℝ)⁻¹) ≤
      ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - #B) := by
    have h5 : #{x | x ∉ B} = n - #B := by
      rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl,
        Fintype.card_fin]
    rw [← h5, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun x _ => factorial_rpow_mono (hS x)
  calc _ ≤ 1 * ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - #B) := by gcongr
    _ = _ := one_mul _

open Classical in
/- The number of permutations in a digraph with a large set on different cycles. -/
private theorem card_many_cycles_le {n r j : ℕ} (S : Fin n → Finset (Fin n))
    (hS : ∀ x, #(S x) ≤ r) :
    (#{σ : Equiv.Perm (Fin n) | (∀ x, σ x ∈ S x) ∧ ∃ B : Finset (Fin n), #B = j ∧
      OnDistinctCycles σ B} : ℝ) ≤
      (n.choose j : ℝ) ^ 2 * ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - j) := by
  classical
  let 𝒮 := powersetCard j (univ : Finset (Fin n))
  let P : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun b =>
    {σ | (∀ x, σ x ∈ S x) ∧ OnDistinctCycles σ b.1 ∧ b.1.image σ = b.2}
  have hsub : ({σ : Equiv.Perm (Fin n) | (∀ x, σ x ∈ S x) ∧ ∃ B : Finset (Fin n), #B = j ∧
      OnDistinctCycles σ B} : Finset (Equiv.Perm (Fin n))) ⊆ (𝒮 ×ˢ 𝒮).biUnion P := by
    intro σ hσ
    obtain ⟨h1, B, h2, h3⟩ := (mem_filter.mp hσ).2
    refine mem_biUnion.mpr ⟨(B, B.image σ), mem_product.mpr ⟨?_, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, h1, h3, rfl⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, h2⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_image_of_injective _ σ.injective, h2]⟩
  have hP : ∀ b ∈ 𝒮 ×ˢ 𝒮, (#(P b) : ℝ) ≤ ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - j) := by
    rintro ⟨B, B'⟩ hb
    obtain ⟨hB, hB'⟩ := mem_product.mp hb
    have hBc := (mem_powersetCard.mp hB).2
    have hBc' := (mem_powersetCard.mp hB').2
    simp only at hBc hBc'
    obtain ⟨β⟩ : Nonempty ({x // x ∈ B} ≃ {x // x ∈ B'}) := by
      rw [← Fintype.card_eq]; simp [hBc, hBc']
    -- complete `σ` off `B` by the fixed bijection
    let T : Fin n → Finset (Fin n) := fun x =>
      if h : x ∈ B then {((β ⟨x, h⟩ : {x // x ∈ B'}) : Fin n)} else S x
    have hT1 : ∀ x, #(T x) ≤ max r 1 := fun x => by
      simp only [T]; split_ifs with h
      · rw [card_singleton]; exact le_max_right _ _
      · exact (hS x).trans (le_max_left _ _)
    have hT2 : ∀ x ∈ B, #(T x) ≤ 1 := fun x hx => by
      simp only [T, hx, dite_true, card_singleton]; exact le_rfl
    let g : Equiv.Perm (Fin n) → Fin n → Fin n := fun σ x =>
      if h : x ∈ B then ((β ⟨x, h⟩ : {x // x ∈ B'}) : Fin n) else σ x
    have hg : ∀ σ ∈ P (B, B'), Function.Injective (g σ) := by
      intro σ hσ x y hxy
      obtain ⟨-, -, him⟩ := (mem_filter.mp hσ).2
      simp only at him
      have hout : ∀ z, z ∉ B → σ z ∉ B' := by
        intro z hz h
        rw [← him] at h
        obtain ⟨w, hw, hwz⟩ := mem_image.mp h
        exact hz (σ.injective hwz ▸ hw)
      simp only [g] at hxy
      split_ifs at hxy with h1 h2 h2
      · exact congrArg Subtype.val (β.injective (Subtype.ext hxy))
      · exact absurd (hxy ▸ (β ⟨x, h1⟩).2) (hout y h2)
      · exact absurd (hxy.symm ▸ (β ⟨y, h2⟩).2) (hout x h1)
      · exact σ.injective hxy
    have hcard : #(P (B, B')) ≤ #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ T x} := by
      refine card_le_card_of_injOn (fun σ => if h : Function.Injective (g σ) then
        Equiv.ofBijective (g σ) (Finite.injective_iff_bijective.mp h) else σ) (fun σ hσ => ?_)
        fun σ hσ σ' hσ' heq => ?_
      · have hi := hg σ hσ
        simp only [hi, dite_true]
        refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
        rw [Equiv.ofBijective_apply]
        simp only [g, T]
        split_ifs with h
        · exact mem_singleton_self _
        · exact (mem_filter.mp hσ).2.1 x
      · have hi := hg σ hσ
        have hi' := hg σ' hσ'
        simp only [hi, hi', dite_true] at heq
        refine eq_of_eq_off_distinct (mem_filter.mp hσ).2.2.1 (mem_filter.mp hσ').2.2.1
          fun x hx => ?_
        have h3 := congrArg (fun e : Equiv.Perm (Fin n) => e x) heq
        simp only [Equiv.ofBijective_apply, g, hx, dite_false] at h3
        exact h3
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · -- no rows at all
      rcases Nat.lt_or_ge j n with hjn | hjn
      · have h4 : P (B, B') = ∅ := by
          refine filter_eq_empty_iff.mpr fun σ _ hσ => ?_
          obtain ⟨x⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          have h5 := card_eq_zero.mp (Nat.le_zero.mp (hS x))
          have h6 := hσ.1 x
          rw [h5] at h6
          exact notMem_empty _ h6
        rw [h4, card_empty, Nat.cast_zero]
        positivity
      · rw [Nat.sub_eq_zero_of_le hjn, pow_zero]
        have h5 := card_perm_le_factorial T (r := 1) (fun x => by simpa using hT1 x) B hT2
        rw [Nat.factorial_one, Nat.cast_one, Real.one_rpow, one_pow] at h5
        exact le_trans (by exact_mod_cast hcard) h5
    · rw [max_eq_left hr] at hT1
      have h5 := card_perm_le_factorial T hT1 B hT2
      rw [hBc] at h5
      exact le_trans (by exact_mod_cast hcard) h5
  calc _ ≤ (#((𝒮 ×ˢ 𝒮).biUnion P) : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ b ∈ 𝒮 ×ˢ 𝒮, (#(P b) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ b ∈ 𝒮 ×ˢ 𝒮, ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - j) := sum_le_sum hP
    _ = _ := by
        rw [sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/- The van der Waerden bound for the number of permutations in a regular digraph. -/
private theorem card_perm_ge {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (S : Fin n → Finset (Fin n))
    (h1 : ∀ x, #(S x) = r) (h2 : ∀ y, #{x | y ∈ S x} = r) :
    (r : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) ≤ #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => if j ∈ S i then 1 else 0
  have h3 : ((r : ℝ)⁻¹ • A) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
    · simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> positivity
    · simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← mul_sum, sum_boole, h2, inv_mul_cancel₀ hr'.ne']
    · simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, h1, inv_mul_cancel₀ hr'.ne']
  have h4 := MathlibExt.LinearAlgebra.Matrix.VanDerWaerdenWanted.van_der_waerden_permanent hn _ h3
  rw [Matrix.permanent_smul, Fintype.card_fin] at h4
  have h5 := MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card (R := ℝ)
      fun j i : Fin n => j ∈ S i
  have h6 : A.permanent = #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} := by
    refine Eq.trans (congrArg Matrix.permanent ?_) (h5.trans (by congr))
    ext i j
    simp only [A, Matrix.of_apply]
  rw [← h6]
  calc (r : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) ≤ (r : ℝ) ^ n * ((r : ℝ)⁻¹ ^ n * A.permanent) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr'.ne', one_pow, one_mul]

private theorem log_factorial_ge {m : ℕ} (hm : 0 < m) :
    m * Real.log m - m ≤ Real.log m.factorial := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.pow_div_factorial_le_exp (m : ℝ) hm'.le m
  have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, Real.log_div (by positivity) h2.ne', Real.log_pow] at h3
  linarith

private theorem log_factorial_le {r : ℕ} (hr : 0 < r) :
    Real.log r.factorial ≤ 1 + Real.log r + r * Real.log r - r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (r + 1) / r by positivity)
    rw [Real.log_div (by positivity) hr'.ne'] at h1
    have h2 : (1 : ℝ) - (((r : ℝ) + 1) / r)⁻¹ = 1 / ((r : ℝ) + 1) := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ r + 1 by positivity)
    rw [mul_one_div_cancel (by positivity)] at h3
    push_cast
    nlinarith

/-- A relation of positive row and column degree `r` on `n` vertices contains a permutation with
fewer than `j` cycles whenever `j > 0` and `j √r ≥ 8n`. -/
theorem exists_perm_few_cycles {n r j : ℕ} (hr : 0 < r) (S : Fin n → Finset (Fin n))
    (h1 : ∀ x, #(S x) = r) (h2 : ∀ y, #{x | y ∈ S x} = r) (hj0 : 0 < j)
    (hj : 8 * (n : ℝ) ≤ j * √r) :
    ∃ σ : Equiv.Perm (Fin n), (∀ x, σ x ∈ S x) ∧
      ∀ B : Finset (Fin n), OnDistinctCycles σ B → #B < j := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun x => x.elim0, fun B _ => by rw [Subsingleton.elim B ∅, card_empty]; exact hj0⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hge := card_perm_ge hn hr S h1 h2
  have hpos : (0 : ℝ) < (r : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) := by positivity
  rcases Nat.lt_or_ge n j with hnj | hjn
  · have h3 : 0 < #{π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} := by
      exact_mod_cast hpos.trans_le hge
    obtain ⟨σ, hσ⟩ := card_pos.mp h3
    refine ⟨σ, (mem_filter.mp hσ).2, fun B _ => lt_of_le_of_lt (card_le_univ B) ?_⟩
    rwa [Fintype.card_fin]
  by_contra hno
  push Not at hno
  have h3 : ({π : Equiv.Perm (Fin n) | ∀ x, π x ∈ S x} : Finset (Equiv.Perm (Fin n))) ⊆
      ({σ : Equiv.Perm (Fin n) | (∀ x, σ x ∈ S x) ∧ ∃ B : Finset (Fin n), #B = j ∧
        OnDistinctCycles σ B} : Finset (Equiv.Perm (Fin n))) := by
    intro σ hσ
    have h4 := (mem_filter.mp hσ).2
    obtain ⟨B, h5, h6⟩ := hno σ h4
    obtain ⟨B', h7, h8⟩ := exists_subset_card_eq h6
    exact mem_filter.mpr ⟨mem_univ _, h4, B', h8, fun x hx y hy => h5 x (h7 hx) y (h7 hy)⟩
  have h4 := card_many_cycles_le (j := j) S fun x => (h1 x).le
  have h5 : (r : ℝ) ^ n * (n.factorial / (n : ℝ) ^ n) ≤
      (n.choose j : ℝ) ^ 2 * ((r.factorial : ℝ) ^ ((r : ℝ)⁻¹)) ^ (n - j) := by
    refine hge.trans (le_trans ?_ h4)
    exact_mod_cast card_le_card h3
  have hch : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn
  have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hjf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have h6 := Real.log_le_log hpos h5
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_rpow hrf, Nat.cast_sub hjn] at h6
  have h7 := log_factorial_ge hn
  have h8 : Real.log (n.choose j) ≤ j * (1 + Real.log n - Real.log j) := by
    have h9 := Real.log_le_log hch (Nat.choose_le_pow_div (α := ℝ) j n)
    rw [Real.log_div (by positivity) hjf.ne', Real.log_pow] at h9
    have h10 := log_factorial_ge hj0
    linarith
  have h9 := log_factorial_le hr
  set Lr := Real.log r with hLr
  have hs0 : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr'
  have hs1 : Lr ≤ 2 * √r - 2 := by
    have h10 := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hr'.le] at h10
    linarith
  -- comparison of `j` with `n`
  have h10 : Real.log 8 + Real.log n - Real.log j ≤ Lr / 2 := by
    have h11 := Real.log_le_log (by positivity) hj
    rw [Real.log_mul (by norm_num) hn'.ne', Real.log_mul hj'.ne' hs0.ne', Real.log_sqrt hr'.le]
      at h11
    linarith
  have h11 : 2 < Real.log 8 := by
    have h12 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [h12]
    linarith [Real.log_two_gt_d9]
  have h12 : (r : ℝ)⁻¹ * Real.log r.factorial ≤ (1 + Lr) / r + Lr - 1 := by
    rw [inv_mul_le_iff₀ hr']
    have : (r : ℝ) * ((1 + Lr) / r + Lr - 1) = 1 + Lr + r * Lr - r := by field_simp
    linarith
  have h13 : ((n : ℝ) - j) * ((1 + Lr) / r) ≤ j / 4 := by
    have h14 : (1 + Lr) / r ≤ 2 / √r := by
      rw [div_le_div_iff₀ hr' hs0]
      calc (1 + Lr) * √r ≤ (2 * √r) * √r := by gcongr; linarith
        _ = 2 * r := by rw [mul_assoc, Real.mul_self_sqrt hr'.le]
    have h15 : 0 ≤ (n : ℝ) - j := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      linarith
    calc ((n : ℝ) - j) * ((1 + Lr) / r) ≤ (n - j) * (2 / √r) := by gcongr
      _ ≤ n * (2 / √r) := by gcongr; linarith
      _ = 8 * n / √r / 4 := by ring
      _ ≤ j / 4 := by gcongr; rw [div_le_iff₀ hs0]; exact hj
  have h16 : ((n : ℝ) - j) * ((r : ℝ)⁻¹ * Real.log r.factorial) ≤
      (n - j) * ((1 + Lr) / r + Lr - 1) := by
    refine mul_le_mul_of_nonneg_left h12 ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  push_cast at h6
  nlinarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
