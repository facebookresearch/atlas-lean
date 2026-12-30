/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.RotationTest
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking

import MathlibExt.GraphTheory.HamiltonCyclePacking.Growth
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidChain
import Mathlib.Tactic

/-!
# Uniform hitting estimates, including tests selected after sampling
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

section
variable {α : Type*} [DecidableEq α] {E F Q : Finset α} {ρ z : ℝ}

private theorem pr_require_inter_eq (hQ : Q ⊆ E) (h : Disjoint Q F) (P : Finset α → Prop) :
    pr E ρ (fun S => Q ⊆ S ∧ P (S ∩ F)) = ρ ^ #Q * pr E ρ (fun S => P (S ∩ F)) := by
  classical
  have h1 : pr E ρ (fun S => Q ⊆ S) = ρ ^ #Q := by
    simpa using pr_cylinder (ρ := ρ) hQ (empty_subset E) (disjoint_empty_right Q)
  rw [← h1, pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_mul_of_disjoint _ _ h]
  · refine ex_congr fun S _ => ?_
    by_cases hs : Q ⊆ S <;> simp [hs]
  · intro S
    simp [subset_inter_iff]
  · intro S
    simp

private theorem pr_few_hits_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hz : 0 < z) (hf : F ⊆ E)
    (hl : 2 * z ≤ ρ * #F) :
    pr E ρ (fun S => (#(S ∩ F) : ℝ) < z) ≤ 2 * Real.exp (-(z / 8)) := by
  set M := ρ * #F with hM
  have hM0 : 0 < M := by linarith
  refine le_trans (pr_mono h0 h1 fun S _ h => ?_) ((pr_card_deviation hf h0 h1 hM0 le_rfl
    (half_pos hM0) (by linarith)).trans ?_)
  · exact le_trans (by rw [← hM]; linarith : M / 2 ≤ -((#(S ∩ F) : ℝ) - ρ * #F))
      (neg_le_abs _)
  · have he : (M / 2) ^ 2 / (4 * M) = M / 16 := by field_simp; ring
    rw [he]
    gcongr 2
    linarith

private theorem pr_require_few_hits_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hz : 0 < z) (hQ : Q ⊆ E)
    (hl : 2 * z ≤ ρ * (#(F ∩ E) - (#Q : ℝ))) :
    pr E ρ (fun S => Q ⊆ S ∧ (#(F ∩ S) : ℝ) < z) ≤ ρ ^ #Q * (2 * Real.exp (-(z / 8))) := by
  let W := (F ∩ E) \ Q
  have hw : W ⊆ E := sdiff_subset.trans inter_subset_right
  have hW : 2 * z ≤ ρ * #W := by
    have ha : #(F ∩ E) ≤ #W + #Q := by
      have := le_card_sdiff Q (F ∩ E)
      unfold W; omega
    have hb : (#(F ∩ E) : ℝ) ≤ #W + (#Q : ℝ) := by exact_mod_cast ha
    exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) h0)
  have hd : Disjoint Q W := disjoint_left.mpr fun _ he he2 => (mem_sdiff.mp he2).2 he
  refine le_trans (pr_mono (B := fun S => Q ⊆ S ∧ (#(S ∩ W) : ℝ) < z) h0 h1 ?_) ?_
  · intro S _ h
    exact ⟨h.1, lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (inter_subset_inter
      Subset.rfl (show W ⊆ F from sdiff_subset.trans inter_subset_left) |>.trans
      (le_of_eq (inter_comm S F))))) h.2⟩
  · rw [pr_require_inter_eq hQ hd (fun A => (#A : ℝ) < z)]
    exact mul_le_mul_of_nonneg_left (pr_few_hits_le h0 h1 hz hw hW) (by positivity)

end

variable {n : ℕ} {G Ea E : Finset (Sym2 (Fin n))} {ρ b z K : ℝ} {t : ℕ}

/-- For `D ≥ 1`, a host with at most `Dn` pairs and degrees at most `D` supports at most
`exp ((2 log D + 5) n)` rotation tests. -/
theorem exists_rotation_tests {D : ℝ} (hD : 1 ≤ D) (hG : (#G : ℝ) ≤ D * n)
    (hdeg : ∀ x, (#{y | s(x, y) ∈ G} : ℝ) ≤ D) :
    ∃ I : Finset (RotationTest n), (∀ w, w ∈ I ↔ w.On G) ∧
      (#I : ℝ) ≤ Real.exp (((2 * Real.log D + 5) * n)) := by
  classical
  let ν := fun x : Fin n => ({y | s(x, y) ∈ G} : Finset (Fin n))
  let P := Fintype.piFinset ν
  let Z := G.powerset.filter fun Z => #Z ≤ n
  let V := (univ : Finset (Finset (Fin n)))
  let J := P ×ˢ V ×ˢ V ×ˢ V ×ˢ Z ×ˢ range (n + 1)
  let key := fun w : RotationTest n => (⇑w.σ, w.X, w.U, w.Ds, w.Z, w.l)
  have inj : Function.Injective key := by
    rintro ⟨σ, X, U, Ds, W, l⟩ ⟨σ', X', U', Ds', W', l'⟩ h
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨hσ, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [show σ = σ' from Equiv.ext (congrFun hσ)]
  have mem : ∀ w, key w ∈ J ↔ w.On G := by
    intro w
    simp [J, key, V, Z, P, Fintype.mem_piFinset, ν, RotationTest.On, and_assoc]
  have fin : {w : RotationTest n | w.On G}.Finite :=
    (J.finite_toSet.preimage inj.injOn).subset fun w hw => (mem w).mpr hw
  let I := fin.toFinset
  have hI : ∀ w, w ∈ I ↔ w.On G := fun w => Set.Finite.mem_toFinset _
  refine ⟨I, hI, le_trans (Nat.cast_le.mpr (card_le_card_of_injOn key
    (t := J) (fun w hw => (mem w).mpr ((hI w).mp hw)) inj.injOn)) ?_⟩
  have hP : (#P : ℝ) ≤ D ^ n := by
    simp only [P, Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ i, (#(ν i) : ℝ) ≤ ∏ _i : Fin n, D := by
            gcongr with i
            exact hdeg i
      _ = D ^ n := by simp
  have hd : 0 < D := by linarith
  have hZ : (#Z : ℝ) ≤ D ^ n * Real.exp n := by
    have h := sum_small_subsets_le (by norm_num : (0 : ℝ) ≤ 1) hD G n
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_iff₀ hd).mpr
      (by rw [mul_comm]; exact hG))) (by positivity))
  have hV : (#V : ℝ) ≤ Real.exp n := by
    simp only [V, card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he n
  have hr : (#(range (n + 1)) : ℝ) ≤ Real.exp n := by
    simpa using Real.add_one_le_exp n
  simp only [J, card_product, Nat.cast_mul]
  calc _ ≤ D ^ n * (Real.exp n * (Real.exp n * (Real.exp n *
        ((D ^ n * Real.exp n) * Real.exp n)))) := by gcongr
    _ = _ := by
      have he : D ^ n = Real.exp (n * Real.log D) := by rw [Real.exp_nat_mul, Real.exp_log hd]
      simp only [he, ← Real.exp_add]
      congr 1; ring

/-- Given the test cover, availability and sampling bounds, the probability that a sample fails its
own hitting tests is at most `#I * K ^ t * exp (ρ * #E / K) * 2 exp (-z / 8)`. -/
theorem pr_not_self_hits_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hz : 0 < z) (hK : 1 ≤ K)
    (I : Finset (RotationTest n)) (hI : ∀ w, w ∈ I ↔ w.On G)
    (hav : ∀ w ∈ I, ∀ Q ⊆ E, #Q ≤ t → b ≤ #(w.help Q) →
      2 * z ≤ ρ * (#(w.help Q ∩ E) - (#Q : ℝ))) :
    pr E ρ (fun R => ¬ HitsTests G R R t b z) ≤
      #I * ((K ^ t * Real.exp (ρ * #E / K)) * (2 * Real.exp (-(z / 8)))) := by
  classical
  let J := E.powerset.filter fun Q => #Q ≤ t
  let P := fun (w : RotationTest n) (Q R : Finset (Sym2 (Fin n))) =>
    b ≤ #(w.help Q) ∧ Q ⊆ R ∧ (#(w.help Q ∩ R) : ℝ) < z
  refine le_trans (pr_mono (B := fun R => ∃ w ∈ I, ∃ Q ∈ J, P w Q R) h0 h1 ?_)
    (pr_exists_card_le h0 h1 I _ ?_)
  · intro R hr hn
    unfold HitsTests at hn
    push Not at hn
    obtain ⟨w, hw, Q, hq, ht, hb, h⟩ := hn
    exact ⟨w, (hI w).mpr hw, Q, mem_filter.mpr ⟨mem_powerset.mpr (hq.trans hr),
      Nat.cast_le.mp ht⟩, hb, hq, h⟩
  · intro w hw
    refine (pr_exists_le J (P w) h0 h1).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_small_subsets_le h0 hK E t)
      (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun Q hQ => ?_
    obtain ⟨he, ht⟩ := mem_filter.mp hQ
    by_cases hb : b ≤ #(w.help Q)
    · exact le_trans (pr_mono h0 h1 fun _ _ h => h.2) (pr_require_few_hits_le h0 h1 hz
        (mem_powerset.mp he) (hav w hw Q (mem_powerset.mp he) ht hb))
    · exact pr_void (fun _ _ h => hb h.1) (by positivity)

/-- Given the test cover, hit and sampling bounds, the probability that a sample fails the hitting
tests for `Ea` is at most `#I * K ^ t * exp (#Ea / K) * 2 exp (-z / 8)`. -/
theorem pr_not_hits_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hz : 0 < z) (hK : 1 ≤ K)
    (I : Finset (RotationTest n)) (hI : ∀ w, w ∈ I ↔ w.On G)
    {u : ℝ} (hE : HitsTests G Ea E t b u) (hu : 2 * z ≤ ρ * u) :
    pr E ρ (fun R => ¬ HitsTests G Ea R t b z) ≤
      #I * ((K ^ t * Real.exp (#Ea / K)) * (2 * Real.exp (-(z / 8)))) := by
  classical
  let J := Ea.powerset.filter fun Q => #Q ≤ t
  let P := fun (w : RotationTest n) (Q R : Finset (Sym2 (Fin n))) =>
    b ≤ #(w.help Q) ∧ (#(w.help Q ∩ R) : ℝ) < z
  refine le_trans (pr_mono (B := fun R => ∃ w ∈ I, ∃ Q ∈ J, P w Q R) h0 h1 ?_)
    (pr_exists_card_le h0 h1 I _ ?_)
  · intro R _ hn
    unfold HitsTests at hn
    push Not at hn
    obtain ⟨w, hw, Q, hq, ht, hb, h⟩ := hn
    exact ⟨w, (hI w).mpr hw, Q, mem_filter.mpr ⟨mem_powerset.mpr hq, Nat.cast_le.mp ht⟩, hb, h⟩
  · intro w hw
    have hJ := sum_small_subsets_le (by norm_num : (0 : ℝ) ≤ 1) hK Ea t
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at hJ
    refine le_trans (pr_exists_card_le h0 h1 J (P w) ?_)
      (mul_le_mul_of_nonneg_right hJ (by positivity))
    intro Q hQ
    obtain ⟨he, ht⟩ := mem_filter.mp hQ
    by_cases hb : b ≤ #(w.help Q)
    · have hc := hE w ((hI w).mp hw) Q (mem_powerset.mp he) (Nat.cast_le.mpr ht) hb
      refine le_trans (pr_mono h0 h1 ?_) (pr_few_hits_le h0 h1 hz inter_subset_right
        (hu.trans (mul_le_mul_of_nonneg_left hc h0)))
      intro S hs h
      rw [← inter_assoc, inter_comm S, inter_assoc, inter_eq_left.mpr hs]
      exact h.2
    · exact pr_void (fun _ _ h => hb h.1) (by positivity)

end MathlibExt.GraphTheory.HamiltonCyclePacking
