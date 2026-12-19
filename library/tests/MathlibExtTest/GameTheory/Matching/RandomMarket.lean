/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CollegeManipulation.RandomMarket
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation

/-! # Tests for random markets and regular sequences

* One student and two colleges of quota one, each finding the student acceptable, with lists of
  length `k = 2` and the uniform distribution on the colleges, form a random market. Both lists of
  the two colleges are equally likely, a list repeating a college has probability zero, and after
  college `0` the next college is `1` with probability one. In the market induced by the list
  `1, 0`, the student finds both colleges acceptable and prefers `1`.
* The sequence of markets with `n` colleges, each of quota one, and no students is regular, with
  `k = 1` and `q̄ = 1`; a sequence with `n + 1` colleges in its `n`-th market is not.
-/

namespace MathlibExtTest.GameTheory.Matching.RandomMarket

open MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
open scoped ENNReal

-- The strict total order ranking `a` above `b` when `r a < r b`.
private abbrev ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total hne := lt_or_gt_of_ne fun e => hne (hr e)

-- The colleges' rank of the student and of an empty seat, and of the sets of students.
private def seatRank : Option (Fin 1) → ℕ := fun o => o.elim 1 fun _ => 0

private def setRank (A : Finset (Fin 1)) : ℕ := if A = ∅ then 1 else 0

private theorem seatRank_injective : Function.Injective seatRank := by decide

private theorem setRank_injective : Function.Injective setRank := by decide

-- One student, two colleges of quota one, each finding the student acceptable.
private abbrev M₁ : ResponsiveMarket (Fin 1) (Fin 2) where
  studentPrefs _ := ofRank (fun o => o.elim 2 fun c => c.val) (by decide)
  collegePrefs _ := ofRank seatRank seatRank_injective
  quota _ := 1
  quota_pos _ := le_rfl
  setPrefs _ := ofRank setRank setRank_injective
  lt_of_quota_lt := by decide
  insert_lt_iff := by decide
  replace_lt_iff _ _ t s _ ht hs := absurd (Subsingleton.elim t s ▸ ht) hs

-- The uniform distribution on `n ≥ 1` colleges.
private noncomputable def uniform (n : ℕ+) : PMF (Fin n) :=
  PMF.ofFintype (fun _ => ((n : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast n.ne_zero) (ENNReal.natCast_ne_top _))

-- This market with lists of length two and the uniform distribution on the two colleges.
private noncomputable def R₁ : RandomMarket (Fin 1) (Fin 2) where
  market := M₁
  k := 2
  one_le_k := by decide
  k_le_card := by simp
  dist := uniform 2
  dist_ne_zero c := by simp [uniform, PMF.ofFintype_apply]

private theorem dist_R₁ (c : Fin 2) : R₁.dist c = (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ := by
  simp [R₁, uniform, PMF.ofFintype_apply]

-- The two lists of the two colleges are equally likely.
example : randomMarkets.1.1 R₁ R₁.k [0, 1] = randomMarkets.1.1 R₁ R₁.k [1, 0] :=
  (randomMarkets.2.1 R₁).2.2.2.2 dist_R₁ [0, 1] [1, 0] (by decide) rfl (by decide) rfl

-- A list repeating a college has probability zero.
example : randomMarkets.1.1 R₁ R₁.k [0, 0] = 0 := by
  by_contra h
  exact absurd ((randomMarkets.2.1 R₁).2.2.2.1 [0, 0] h).1 (by decide)

-- After college `0`, the next college is `1` with probability one.
example : R₁.nextCollege [0] 1 = 1 := by
  rw [(randomMarkets.2.1 R₁).2.2.1 [0] ⟨1, by decide⟩ 1]
  simp only [List.mem_singleton, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton, dist_R₁,
    Fintype.card_fin, Nat.cast_ofNat]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The student with the list `1, 0` finds both colleges acceptable and prefers college `1`.
example (s : Fin 1) :
    ((randomMarkets.1.2.2.1 R₁ fun _ => [1, 0]).studentPrefs s).lt (some 0) none ∧
      ((randomMarkets.1.2.2.1 R₁ fun _ => [1, 0]).studentPrefs s).lt (some 1) (some 0) := by
  have h := (randomMarkets.2.2.2.1 R₁ fun _ => [1, 0])
  refine ⟨(h.2.2.2.1 s 0).2 (by decide), (h.2.2.2.2 s 1 0 (by decide) (by decide)).2 ?_⟩
  decide

-- A college-admissions market with no students and colleges of quota one.
private def emptyMarket (n : ℕ) : ResponsiveMarket Empty (Fin n) where
  studentPrefs := fun s => s.elim
  collegePrefs _ := ofRank (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
  quota _ := 1
  quota_pos _ := le_rfl
  setPrefs _ := ofRank (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
  lt_of_quota_lt _ A h := by simp [Finset.eq_empty_of_isEmpty A] at h
  insert_lt_iff _ _ s := s.elim
  replace_lt_iff _ _ t := t.elim

-- The random market with `n` such colleges, lists of length one and the uniform distribution.
private noncomputable def emptyRandom (n : ℕ+) : RandomMarket Empty (Fin n) where
  market := emptyMarket n
  k := 1
  one_le_k := le_rfl
  k_le_card := by
    rw [Fintype.card_fin]
    exact n.pos
  dist := uniform n
  dist_ne_zero c := by simp [uniform, PMF.ofFintype_apply]

-- The sequence of these random markets is regular, with `k = 1` and `q̄ = 1`.
example : randomMarkets.1.2.2.2 (fun _ => Empty) (fun n => Fin n) emptyRandom := by
  rw [randomMarkets.2.2.2.2]
  refine ⟨fun n => Fintype.card_fin n, 1, 1, le_rfl, le_rfl, fun n => ⟨rfl, fun _ => le_rfl, ?_,
    fun _ s => s.elim⟩⟩
  simp

-- A sequence with `n + 1` colleges in its `n`-th market is not regular.
example (Γ : (n : ℕ+) → RandomMarket Empty (Fin (n + 1))) :
    ¬ randomMarkets.1.2.2.2 (fun _ => Empty) (fun n => Fin (n + 1)) Γ := by
  rw [randomMarkets.2.2.2.2]
  rintro ⟨h, -⟩
  exact absurd (h 1) (by decide)

end MathlibExtTest.GameTheory.Matching.RandomMarket
