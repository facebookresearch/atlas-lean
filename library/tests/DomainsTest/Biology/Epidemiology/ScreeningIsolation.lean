/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ScreeningIsolation
import Mathlib.Tactic.NormNum

/-!
# Tests for isolation under periodic screening

The first positive test is on the least day of a positive test when there is one. An infection with
tests on the odd days gives the removed fractions `3 / 4 > 1 / 4 > 0` for three limits of detection.
The last example shows that the theorem needs the viral load to vanish before some day.
-/

open Set
open Domains.Biology.Epidemiology.ScreeningIsolation

namespace DomainsTest.Biology.Epidemiology.ScreeningIsolation

/-- The first positive test is on day `t` exactly when `t` is the least day of a positive test. -/
private theorem firstPositiveTest_eq_coe_iff {V : ℤ → ℝ} {D : ℕ} {φ : Fin D} {L : ℝ} {t : ℤ} :
    firstPositiveTest V φ L = t ↔ IsLeast {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]} t := by
  refine ⟨fun h => ?_, fun h => (WithTop.coe_mono.map_isLeast h).csInf_eq⟩
  have hbdd : BddBelow ((↑) '' {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]} : Set (WithTop ℤ)) := by
    by_contra hb
    exact WithTop.coe_ne_top (h.symm.trans (WithTop.sInf_of_not_bddBelow hb))
  have hglb := WithTop.isGLB_sInf' hbdd
  rw [← firstPositiveTest, h] at hglb
  have hle : ∀ s ∈ {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]}, t ≤ s := fun s hs =>
    WithTop.coe_le_coe.1 (hglb.1 (mem_image_of_mem _ hs))
  refine ⟨?_, hle⟩
  by_contra ht
  have hlt : ((t + 1 : ℤ) : WithTop ℤ) ≤ t := hglb.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.2 ((hle s hs).lt_of_ne (by rintro rfl; exact ht hs))
  have := WithTop.coe_le_coe.1 hlt
  omega

/-- Without a positive test, `firstPositiveTest` is `⊤`. -/
private theorem firstPositiveTest_eq_top {V : ℤ → ℝ} {D : ℕ} {φ : Fin D} {L : ℝ}
    (h : ∀ t : ℤ, t ≡ (φ : ℕ) [ZMOD D] → V t ≤ L) : firstPositiveTest V φ L = ⊤ := by
  rw [firstPositiveTest, show {t : ℤ | L < V t ∧ t ≡ (φ : ℕ) [ZMOD D]} = ∅ from
    eq_empty_of_forall_notMem fun t ht => (h t ht.2).not_gt ht.1, image_empty, WithTop.sInf_empty]

/-! ### One infection -/

/-- Viral loads `10`, `1000`, `100`, `10` on the days `1`, `2`, `3`, `4`, and `0` on other days. -/
private noncomputable def load (t : ℤ) : ℝ :=
  if t = 1 then 10 else if t = 2 then 1000 else if t = 3 then 100 else if t = 4 then 10 else 0

/-- The infectiousness is `1` on each of the days `1`, `2`, `3`, `4`, and `0` on other days. -/
private noncomputable def infectiousness (t : ℤ) : ℝ := if t ∈ Finset.Icc 1 4 then 1 else 0

/-- With tests on the odd days and `L = 5`, the first positive test is on day `1`. -/
private theorem firstPositiveTest_five : firstPositiveTest load (1 : Fin 2) 5 = (1 : ℤ) := by
  refine firstPositiveTest_eq_coe_iff.2 ⟨⟨by norm_num [load], rfl⟩, fun t ht => ?_⟩
  have h := ht.1
  unfold load at h
  split_ifs at h <;> first | omega | norm_num at h

/-- With `L = 50`, the test on day `1` is negative, and the first positive test is on day `3`. -/
private theorem firstPositiveTest_fifty : firstPositiveTest load (1 : Fin 2) 50 = (3 : ℤ) := by
  refine firstPositiveTest_eq_coe_iff.2 ⟨⟨by norm_num [load], rfl⟩, fun t ⟨h, hmod⟩ => ?_⟩
  replace hmod : t % 2 = 1 := hmod
  unfold load at h
  split_ifs at h <;> first | omega | norm_num at h

/-- With `L = 100`, no test on an odd day is positive: the viral load `100` on day `3` does not
exceed the limit of detection. -/
private theorem firstPositiveTest_hundred : firstPositiveTest load (1 : Fin 2) 100 = ⊤ := by
  refine firstPositiveTest_eq_top fun t hmod => ?_
  replace hmod : t % 2 = 1 := hmod
  unfold load
  split_ifs <;> first | omega | norm_num

/-- With tests on the even days instead, the test on day `2` is positive for `L = 100`. -/
example : firstPositiveTest load (0 : Fin 2) 100 = (2 : ℤ) := by
  refine firstPositiveTest_eq_coe_iff.2 ⟨⟨by norm_num [load], rfl⟩, fun t ht => ?_⟩
  have h := ht.1
  unfold load at h
  split_ifs at h <;> first | omega | norm_num at h

private theorem tsum_infectiousness : ∑' t, infectiousness t = 4 := by
  unfold infectiousness
  rw [tsum_eq_sum (s := Finset.Icc 1 4) fun t ht => ite_eq_right ht,
    Finset.sum_congr rfl fun t ht => ite_eq_left ht]
  norm_num

/-- If `n` of the days `1`, `2`, `3`, `4` are not before day `u`, then isolation from day `u` on
removes the fraction `n / 4`. -/
private theorem removedFraction_infectiousness {u : WithTop ℤ} (n : ℕ)
    (hn : ((Finset.Icc 1 4).filter fun t : ℤ => u ≤ t).card = n) :
    removedFraction infectiousness u = n / 4 := by
  rw [removedFraction, tsum_infectiousness, tsum_subtype, ← hn, Finset.card_filter, Nat.cast_sum,
    tsum_eq_sum (s := Finset.Icc 1 4) fun t ht => by simp [indicator, infectiousness, ht]]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h : u ≤ t <;> simp [infectiousness, h, Finset.mem_Icc.1 ht]

/-- With a turnaround time of one day and no symptoms, the limits of detection `5`, `50` and `100`
lead to isolation on day `2`, on day `4` and never. This removes `3 / 4`, `1 / 4` and none of the
infectiousness. -/
example : removedFraction infectiousness (isolationDay load (1 : Fin 2) 5 1 ⊤) = 3 / 4 ∧
    removedFraction infectiousness (isolationDay load (1 : Fin 2) 50 1 ⊤) = 1 / 4 ∧
    removedFraction infectiousness (isolationDay load (1 : Fin 2) 100 1 ⊤) = 0 := by
  unfold isolationDay
  rw [firstPositiveTest_five, firstPositiveTest_fifty, firstPositiveTest_hundred]
  exact ⟨(removedFraction_infectiousness 3 (by decide)).trans (by norm_num),
    (removedFraction_infectiousness 1 (by decide)).trans (by norm_num),
    (removedFraction_infectiousness 0 (by decide)).trans (by norm_num)⟩

/-- Symptoms on day `3` lead to isolation on that day, both when the first positive test is on day
`3` and has a turnaround time of one day, and when no test is positive. -/
example : isolationDay load (1 : Fin 2) 50 1 (3 : ℤ) = (3 : ℤ) ∧
    isolationDay load (1 : Fin 2) 100 1 (3 : ℤ) = (3 : ℤ) := by
  unfold isolationDay
  rw [firstPositiveTest_fifty, firstPositiveTest_hundred]
  exact ⟨rfl, rfl⟩

/-- The infection satisfies the hypotheses of the theorem. -/
example (T : ℕ) (ts : WithTop ℤ) : AntitoneOn
    (fun L => removedFraction infectiousness (isolationDay load (1 : Fin 2) L T ts)) (Ici 0) := by
  refine antitoneOn_removedFraction_isolationDay (t₀ := 1) (fun t => ?_) (fun t ht => ?_)
    (fun t => ?_) (fun t ht => ?_) ?_ _ T ts
  · unfold load
    split_ifs <;> norm_num
  · unfold load
    split_ifs <;> first | omega | rfl
  · unfold infectiousness
    split_ifs <;> norm_num
  · unfold infectiousness
    simp only [Finset.mem_Icc]
    split_ifs <;> first | omega | rfl
  · rw [tsum_infectiousness]
    norm_num

/-! ### A viral load that does not vanish in the past -/

/-- The viral load is `1` on each day before day `1`, and `2` from day `1` on. -/
private noncomputable def persistentLoad (t : ℤ) : ℝ := if t < 1 then 1 else 2

/-- With daily tests of `persistentLoad`, the removed fraction increases from `0` to `1` when the
limit of detection increases from `0` to `1`: for `L = 0` all tests are positive, so none is the
first, and for `L = 1` the first positive test is on day `1`. -/
example : removedFraction infectiousness (isolationDay persistentLoad (0 : Fin 1) 0 0 ⊤) = 0 ∧
    removedFraction infectiousness (isolationDay persistentLoad (0 : Fin 1) 1 0 ⊤) = 1 := by
  have h₀ : firstPositiveTest persistentLoad (0 : Fin 1) 0 = ⊤ := by
    by_contra h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
    have hle : t ≤ t - 1 := (firstPositiveTest_eq_coe_iff.1 ht.symm).2
      ⟨by unfold persistentLoad; split_ifs <;> norm_num, Int.modEq_one⟩
    omega
  have h₁ : firstPositiveTest persistentLoad (0 : Fin 1) 1 = (1 : ℤ) := by
    refine firstPositiveTest_eq_coe_iff.2
      ⟨⟨by norm_num [persistentLoad], Int.modEq_one⟩, fun t ht => ?_⟩
    have h := ht.1
    unfold persistentLoad at h
    split_ifs at h <;> first | omega | norm_num at h
  unfold isolationDay
  rw [h₀, h₁]
  exact ⟨(removedFraction_infectiousness 0 (by decide)).trans (by norm_num),
    (removedFraction_infectiousness 4 (by decide)).trans (by norm_num)⟩

end DomainsTest.Biology.Epidemiology.ScreeningIsolation
