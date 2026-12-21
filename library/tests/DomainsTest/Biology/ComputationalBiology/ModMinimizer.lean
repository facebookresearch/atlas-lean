/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ModMinimizer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the density of the extended mod-minimizer
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ModMinimizer

open Domains.Biology.ComputationalBiology.ModMinimizer

/-- The binary context `1 1 0 1 1`. -/
def c5 : Fin 5 → Fin 2 := fun i => if i.val = 2 then 0 else 1

/-- The binary context `1 0 1 1 1`. -/
def d5 : Fin 5 → Fin 2 := fun i => if i.val = 1 then 0 else 1

/-- The order on `1`-mers by the value of their letter. -/
noncomputable def ord1 : (Fin 1 → Fin 2) → ℝ := fun x => ((x 0 : ℕ) : ℝ)

/-- The scheme that always selects the first `k`-mer, for `w = 2`, `k = 1`. -/
def f0 : (Fin (2 + 1 - 1) → Fin 2) → Fin 2 := fun _ => 0

/-- The scheme that always selects the second `k`-mer, for `w = 2`, `k = 1`. -/
def f1 : (Fin (2 + 1 - 1) → Fin 2) → Fin 2 := fun _ => 1

/-- A scheme for `w = 3`, `k = 1` that can move back. -/
def jumpBack : (Fin (3 + 1 - 1) → Fin 2) → Fin 3 :=
  fun W => if W ⟨0, by norm_num⟩ = 1 then 2 else 0

/-- The string `0 1 0 1`. -/
def r4 : Fin 4 → Fin 2 := fun i => if i.val % 2 = 0 then 0 else 1

/-- The string `0 0 1 1`. -/
def u4 : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1

/-! ### Substrings, windows and the leftmost smallest `t`-mer -/

/-- `c5[1..3)` is `1 0`. -/
example : tmer c5 2 1 (by norm_num) = fun j => if j.val = 1 then 0 else 1 := by
  decide

/-- The two windows of `c5` for `w = 2`, `k = 3` are `1 1 0 1` and `1 0 1 1`. -/
example : firstWindow (w := 2) (k := 3) c5 = fun j => if j.val = 2 then 0 else 1 := by
  decide

example : secondWindow (w := 2) (k := 3) c5 = fun j => if j.val = 1 then 0 else 1 := by
  decide

/-- The smallest letter of `1 1 0 1 1` sits at position `2`. -/
theorem minimizerPos_c5 : minimizerPos ord1 c5 = 2 := by
  refine minimizerPos_eq ord1 c5 2 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, c5]
  · interval_cases z <;> simp [ord1, tmer, c5]

/-- The smallest letter of `1 0 1 1 1` sits at position `1`. -/
theorem minimizerPos_d5 : minimizerPos ord1 d5 = 1 := by
  refine minimizerPos_eq ord1 d5 1 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, d5]
  · interval_cases z
    simp [ord1, tmer, d5]

/-- Ties go to the leftmost `t`-mer: in `1 1 1` all letters tie and the position is `0`. -/
example : minimizerPos ord1 (fun _ : Fin 3 => (1 : Fin 2)) = 0 :=
  minimizerPos_eq ord1 _ 0 (by norm_num) (fun z hz => by simp [ord1, tmer])
    (fun z hz hz0 => absurd hz0 (Nat.not_lt_zero z))

/-- When the string is shorter than `t`, the position is `0`. -/
example : minimizerPos ord1 (fun i : Fin 0 => i.elim0) = 0 := by
  simp [minimizerPos]

theorem minimizerPos_first_c5 : minimizerPos ord1 (firstWindow (w := 2) (k := 3) c5) = 2 := by
  refine minimizerPos_eq ord1 _ 2 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, firstWindow, c5]
  · interval_cases z <;> simp [ord1, tmer, firstWindow, c5]

theorem minimizerPos_second_c5 : minimizerPos ord1 (secondWindow (w := 2) (k := 3) c5) = 1 := by
  refine minimizerPos_eq ord1 _ 1 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, secondWindow, c5]
  · interval_cases z
    simp [ord1, tmer, secondWindow, c5]

theorem minimizerPos_first_d5 : minimizerPos ord1 (firstWindow (w := 2) (k := 3) d5) = 1 := by
  refine minimizerPos_eq ord1 _ 1 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, firstWindow, d5]
  · interval_cases z
    simp [ord1, tmer, firstWindow, d5]

theorem minimizerPos_second_d5 : minimizerPos ord1 (secondWindow (w := 2) (k := 3) d5) = 0 := by
  refine minimizerPos_eq ord1 _ 0 (by norm_num) (fun z hz => ?_) (fun z hz hz0 => ?_)
  · have : z < 5 := by omega
    interval_cases z <;> simp [ord1, tmer, secondWindow, d5]
  · exact absurd hz0 (Nat.not_lt_zero z)

/-! ### The mod-minimizer on concrete contexts (`w = 2`, `k = 3`, `t = 1`) -/

/-- In `1 1 0 1 1` the windows select the `k`-mers at `2 mod 2 = 0` and `1 mod 2 = 1`, that is
at positions `0` and `2` of the context, so the context is charged. -/
example : (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1 (firstWindow c5) : ℕ) = 0 ∧
    (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1 (secondWindow c5) : ℕ) = 1 ∧
    Charged (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1) c5 := by
  simp only [Charged, modMinimizer, minimizerPos_first_c5, minimizerPos_second_c5]
  decide

/-- In `1 0 1 1 1` both windows select the `k`-mer at position `1` of the context. -/
example : (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1 (firstWindow d5) : ℕ) = 1 ∧
    (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1 (secondWindow d5) : ℕ) = 0 ∧
    ¬ Charged (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1) d5 := by
  simp only [Charged, modMinimizer, minimizerPos_first_d5, minimizerPos_second_d5]
  decide

/-- The characterization of charged contexts agrees with both contexts: the smallest letter of
`c5` is at `2 ≡ 0 (mod 2)` and that of `d5` at `1 ≢ 0 (mod 2)`. -/
example : Charged (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1) c5 ∧
    ¬ Charged (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1) d5 := by
  rw [(modMinimizer_window_step (w := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      ord1 c5).2,
    (modMinimizer_window_step (w := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      ord1 d5).2, minimizerPos_c5,
    minimizerPos_d5]
  decide

/-- The extended mod-minimizer with the constant anchor `3` selects `3 mod 2 = 1`. -/
example (W : Fin (2 + 3 - 1) → Fin 2) :
    (extModMinimizer (k := 3) (t := 1) (by norm_num : 0 < 2) (fun _ => ⟨3, by norm_num⟩) W :
      ℕ) = 1 := by
  simp [extModMinimizer]

/-- The minimizer anchor of `1 1 0 1` is `2`. -/
example : (minimizerAnchor (w := 2) (k := 3) (by norm_num) ord1 (firstWindow c5) : ℕ) = 2 :=
  minimizerPos_first_c5

example : modMinimizer (k := 3) (by norm_num : 0 < 2) ord1 =
    extModMinimizer (by norm_num) (minimizerAnchor (by norm_num) ord1) :=
  modMinimizer_eq_extModMinimizer _ _ ord1

/-! ### Forward schemes and charged contexts -/

example : IsForward (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1) :=
  isForward_modMinimizer _ (by norm_num) (by norm_num) ord1

/-- `jumpBack` selects position `2` in `1 0 0` and `0` in `0 0 0`, moving back. -/
example : ¬ IsForward jumpBack := by
  intro h
  have := h (fun i => if i.val = 0 then 1 else 0)
  revert this
  decide

/-- Every context is charged for the scheme that always selects the first `k`-mer. -/
theorem charged_f0 (c : Fin (2 + 1) → Fin 2) : Charged f0 c := by
  simp [Charged, f0]

/-- For the scheme `f1` the first window's `k`-mer starts at `1` of the context and the second's
at `2`, so every context is charged. -/
example (c : Fin (2 + 1) → Fin 2) : Charged f1 c := by
  simp [Charged, f1]

/-! ### Windows, selected positions and densities -/

/-- The window `W_1` of `1 0 1 1` (`m = 2`, `w = 2`, `k = 1`) is `0 1`. -/
example : window (w := 2) (k := 1) (m := 2) (fun i => if i.val = 1 then 0 else 1) 1
    (by norm_num) = fun j => if j.val = 0 then 0 else 1 := by
  decide

example (s : Fin (2 + (2 + 1 - 1)) → Fin 2) : selPos f1 s 2 = 3 ∧ selPos f1 s 5 = 0 := by
  simp [selPos, f1]

/-- With `f0` on a string with `3` windows and `4` `k`-mers the particular density is `3 / 4`. -/
example (s : Fin (2 + (2 + 1 - 1)) → Fin 2) : particularDensity f0 s = 3 / 4 := by
  have h : selPos f0 s = fun i => if i ≤ 2 then i else 0 := by
    funext i
    by_cases hi : i ≤ 2 <;> simp [selPos, hi, f0]
  rw [particularDensity, h]
  have : ((Finset.range (2 + 1)).image (fun i => if i ≤ 2 then i else 0)).card = 3 := by decide
  rw [this]
  norm_num

/-- With `f0` on strings with `2` windows the expected particular density is `2 / 3`. -/
example : expectedDensity f0 1 = 2 / 3 := by
  have h : ∀ s : Fin (1 + (2 + 1 - 1)) → Fin 2, particularDensity f0 s = 2 / 3 := by
    intro s
    have h' : selPos f0 s = fun i => if i ≤ 1 then i else 0 := by
      funext i
      by_cases hi : i ≤ 1 <;> simp [selPos, hi, f0]
    rw [particularDensity, h']
    have : ((Finset.range (1 + 1)).image (fun i => if i ≤ 1 then i else 0)).card = 2 := by
      decide
    rw [this]
    norm_num
  rw [expectedDensity, Finset.expect_congr rfl (fun s _ => h s),
    Finset.expect_const Finset.univ_nonempty]

/-- Two of the four strings of length `2` have equal letters. -/
example : uniformProb 2 (fun c : Fin 2 → Fin 2 => c 0 = c 1) = 1 / 2 := by
  rw [uniformProb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun c : Fin 2 → Fin 2 => c 0 = c 1).card = 2 := by decide
  rw [this]
  norm_num

/-- The scheme `f0` charges every context, so its density is `1`. -/
theorem hasDensity_f0 : HasDensity f0 1 := by
  have h := IsForward.hasDensity (f := f0) (fun c => by simp [f0])
  have h1 : uniformProb (2 + 1) (Charged f0) = 1 := by
    rw [uniformProb, Nat.card_congr (Equiv.subtypeUnivEquiv charged_f0),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rwa [h1] at h

/-- The family made of `f0` alone, drawn uniformly, has density `1`. -/
theorem hasRandomDensity_f0 : HasRandomDensity (fun _ : Unit => f0) 1 := by
  unfold HasRandomDensity
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact hasDensity_f0

/-- Negative test: the density of `f0` is not `0`, since a limit is unique. -/
example : ¬ HasDensity f0 0 := fun h => by
  have := tendsto_nhds_unique h hasDensity_f0
  norm_num at this

/-- Negative test: the family made of `f0` alone does not have density `0`. -/
example : ¬ HasRandomDensity (fun _ : Unit => f0) 0 := fun h => by
  have := tendsto_nhds_unique h hasRandomDensity_f0
  norm_num at this

/-- Theorem 1 for `w = 2`, `k = 3`, `r = 1`, so `t = 1 + (2 mod 2) = 1`. -/
example : HasDensity (modMinimizer (k := 3) (by norm_num : 0 < 2) ord1)
    (uniformProb (2 + 3) fun c => minimizerPos ord1 c % 2 = 0) :=
  hasDensity_modMinimizer (r := 1) (by norm_num) (by norm_num) (by norm_num) ord1

/-! ### Repeated `t`-mers and random orders -/

/-- `0 1 0 1` repeats the `2`-mer `0 1` at positions `0` and `2`. -/
example : HasRepeatedTmer r4 2 := ⟨0, 2, by norm_num, by norm_num, by norm_num, by decide⟩

/-- The `2`-mers `0 0`, `0 1`, `1 1` of `0 0 1 1` are distinct. -/
example : ¬ HasRepeatedTmer u4 2 := by
  rintro ⟨x, y, hx, hy, hne, heq⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have : x ≤ 2 := by omega
  have : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> simp_all [tmer, u4]

/-- The union bound for strings of length `4` and `t = 2` over two letters. -/
example : uniformProb 4 (fun s : Fin 4 → Fin 2 => HasRepeatedTmer s 2) ≤ 9 / 4 := by
  have := uniformProb_hasRepeatedTmer_le (α := Fin 2) 4 2
  norm_num at this
  linarith

/-- A permutation order takes values less than `σ ^ t = 4`. -/
example (π : Equiv.Perm (Fin 2 → Fin 2)) (x : Fin 2 → Fin 2) : randomOrder π x < 4 := by
  have h := (Fintype.equivFin (Fin 2 → Fin 2) (π x)).isLt
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  norm_num at h
  simp only [randomOrder]
  exact_mod_cast h

/-- A permutation order separates distinct `t`-mers. -/
example (π : Equiv.Perm (Fin 2 → Fin 2)) :
    randomOrder π (fun _ => 0) ≠ randomOrder π (fun _ => 1) := by
  intro h
  simp only [randomOrder, Nat.cast_inj] at h
  have := congrFun (π.injective ((Fintype.equivFin _).injective (Fin.ext h))) 0
  simp at this

end DomainsTest.Biology.ComputationalBiology.ModMinimizer
