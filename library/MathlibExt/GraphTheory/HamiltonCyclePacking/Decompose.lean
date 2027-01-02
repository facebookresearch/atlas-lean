/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extend
public import MathlibExt.GraphTheory.HamiltonCyclePacking.PathForest

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Decomposing a nearly complete graph on an even number of labels into linear forests
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset SimpleGraph

/-- The class of the label sum modulo `2 h`. -/
def cls (h x y : ℕ) : ℕ := (x + y) % (2 * h) / 2

/-- The difference of two labels. -/
def ds (x y : ℕ) : ℕ := (x - y) + (y - x)

private theorem cls_comm (h x y : ℕ) : cls h x y = cls h y x := by rw [cls, cls, add_comm]

private theorem ds_comm (x y : ℕ) : ds x y = ds y x := by unfold ds; omega

/-- For labels below `2h` and `j < h`, class `j` consists of sums `2j` and `2j + 1`, with or
without the extra summand `2h`. -/
theorem cls_eq_iff {h x y j : ℕ} (hx : x < 2 * h) (hy : y < 2 * h) (hj : j < h) :
    cls h x y = j ↔ x + y = 2 * j ∨ x + y = 2 * j + 1 ∨ x + y = 2 * j + 2 * h ∨
      x + y = 2 * j + 1 + 2 * h := by
  unfold cls
  rcases Nat.lt_or_ge (x + y) (2 * h) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega

/-- For positive `h` every sum class is less than `h`. -/
theorem cls_lt {h x y : ℕ} (hh : 0 < h) : cls h x y < h := by
  unfold cls
  have := Nat.mod_lt (x + y) (show 0 < 2 * h by omega)
  omega

open Classical in
/-- The colour of a pair of labels: a difference colour if the difference is one of the values
`dl i` and `i` is not returned at the sum class, and the sum class otherwise. -/
noncomputable def kap {t : ℕ} (h : ℕ) (dl : Fin t → ℕ) (I : ℕ → Finset (Fin t)) (x y : ℕ) : ℕ :=
  if H : ∃ i : Fin t, dl i = ds x y ∧ i ∉ I (cls h x y) then h + (H.choose : ℕ) else cls h x y

/-- The colour of a pair does not depend on its order. -/
theorem kap_comm {t : ℕ} (h : ℕ) (dl : Fin t → ℕ) (I : ℕ → Finset (Fin t)) (x y : ℕ) :
    kap h dl I x y = kap h dl I y x := by
  unfold kap
  simp only [ds_comm x y, cls_comm h x y]

/-- With distinct selected differences, a pair of difference `dl i` has colour `h + i` if its sum
class does not exclude `i`. -/
theorem kap_of_mem {t : ℕ} {h : ℕ} {dl : Fin t → ℕ} (hinj : Function.Injective dl)
    {I : ℕ → Finset (Fin t)} {x y : ℕ} {i : Fin t} (hi : dl i = ds x y) (hI : i ∉ I (cls h x y)) :
    kap h dl I x y = h + i := by
  unfold kap
  have H : ∃ i : Fin t, dl i = ds x y ∧ i ∉ I (cls h x y) := ⟨i, hi, hI⟩
  rw [dite_eq_left H]
  have : H.choose = i := hinj (H.choose_spec.1.trans hi.symm)
  rw [this]

/-- If no selected difference matches outside the exclusion set, the colour is the sum class. -/
theorem kap_of_not {t : ℕ} {h : ℕ} {dl : Fin t → ℕ} {I : ℕ → Finset (Fin t)} {x y : ℕ}
    (H : ¬ ∃ i : Fin t, dl i = ds x y ∧ i ∉ I (cls h x y)) : kap h dl I x y = cls h x y := by
  unfold kap
  rw [dite_eq_right H]

/-- For positive `h`, the colour lies below `h + t`. -/
theorem kap_lt {t : ℕ} {h : ℕ} (hh : 0 < h) (dl : Fin t → ℕ) (I : ℕ → Finset (Fin t)) (x y : ℕ) :
    kap h dl I x y < h + t := by
  unfold kap
  split_ifs with H
  · have := H.choose.isLt; omega
  · have := cls_lt (x := x) (y := y) hh; omega

/-- A colour below `h` equals the sum class of the pair. -/
theorem kap_eq_of_lt {t : ℕ} {h : ℕ} {dl : Fin t → ℕ} {I : ℕ → Finset (Fin t)} {x y j : ℕ}
    (hj : j < h) (H : kap h dl I x y = j) : cls h x y = j := by
  unfold kap at H
  split_ifs at H with H'
  · omega
  · exact H

/-- For positive `h`, a pair coloured `h + i` has difference `dl i`. -/
theorem kap_eq_add {t : ℕ} {h : ℕ} (hh : 0 < h) {dl : Fin t → ℕ} {I : ℕ → Finset (Fin t)}
    {x y : ℕ} {i : Fin t} (H : kap h dl I x y = h + i) : ds x y = dl i := by
  unfold kap at H
  split_ifs at H with H'
  · have h1 : H'.choose = i := Fin.ext (by omega)
    rw [← h1]; exact H'.choose_spec.1.symm
  · have := cls_lt (x := x) (y := y) hh; omega

/-- The colour class `c` outside the leave `F`. -/
def piece {n : ℕ} (h : ℕ) (F : SimpleGraph (Fin n)) (κ : ℕ → ℕ → ℕ) (hκ : ∀ x y, κ x y = κ y x)
    (c : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ ¬ F.Adj x y ∧ κ x y = c
  symm.symm x y H := ⟨H.1.symm, H.2.2.1, H.2.1, fun H' => H.2.2.2.1 H'.symm, by
    rw [hκ]; exact H.2.2.2.2⟩
  loopless.irrefl x H := H.1 rfl

/-- A graph whose edges join labels below `2h` in a single sum class `j < h` is acyclic. -/
theorem isAcyclic_sumClass {n h : ℕ} {L : SimpleGraph (Fin n)} {j : ℕ} (hj : j < h)
    (hL : ∀ x y, L.Adj x y → x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j) : L.IsAcyclic := by
  -- rank along the zigzag path
  let u : ℕ → ℕ := fun x => if j ≤ x then x - j else x + 2 * h - j
  let ρ : Fin n → ℕ := fun x => if u x = 0 then 0 else if u x ≤ h then 2 * u x - 1 else
    2 * (2 * h - u x)
  have key : ∀ x y : Fin n, L.Adj x y → ρ x + 1 = ρ y ∨ ρ y + 1 = ρ x := by
    intro x y hxy
    obtain ⟨hx, hy, hc⟩ := hL x y hxy
    have hne : x.val ≠ y.val := fun h' => hxy.ne (Fin.ext h')
    rw [cls_eq_iff hx hy hj] at hc
    simp only [ρ, u]
    split_ifs <;> omega
  have inj : ∀ x y : Fin n, x.val < 2 * h → y.val < 2 * h → ρ x = ρ y → x = y := by
    intro x y hx hy hxy
    apply Fin.ext
    simp only [ρ, u] at hxy
    split_ifs at hxy <;> omega
  refine isAcyclic_of_rank ρ (fun x y hxy => by have := key x y hxy; omega) ?_
  intro x y z hy hz h1 h2
  have h3 := key x y hy
  have h4 := key x z hz
  exact inj y z (hL x y hy).2.1 (hL x z hz).2.1 (by omega)

/-- A graph in which all adjacent labels have the same absolute difference is acyclic. -/
theorem isAcyclic_difference {n δ : ℕ} {L : SimpleGraph (Fin n)}
    (hL : ∀ x y : Fin n, L.Adj x y → ds x y = δ) : L.IsAcyclic := by
  refine isAcyclic_of_rank (fun x => x.val) (fun x y hxy h' => hxy.ne (Fin.ext h')) ?_
  intro x y z hy hz h1 h2
  have h3 := hL x y hy
  have h4 := hL x z hz
  unfold ds at h3 h4
  exact Fin.ext (by omega)

/-- For `j < h`, at most four ordered pairs of distinct labels below `2h` have sum class `j` and a
prescribed absolute difference. -/
theorem card_cls_ds_le {n h j δ : ℕ} (hj : j < h) :
    #{a : Fin n × Fin n | a.1 ≠ a.2 ∧ a.1.val < 2 * h ∧ a.2.val < 2 * h ∧
      cls h a.1 a.2 = j ∧ ds a.1 a.2 = δ} ≤ 4 := by
  classical
  let f : Fin n × Fin n → Bool × Bool := fun a =>
    (decide (a.1.val < a.2.val), decide (a.1.val + a.2.val < 2 * h))
  have : #(univ : Finset (Bool × Bool)) = 4 := rfl
  rw [← this]
  refine card_le_card_of_injOn f (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' heq
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hx'
  rw [cls_eq_iff h2 h3 hj] at h4
  rw [cls_eq_iff h2' h3' hj] at h4'
  simp only [f, Prod.mk.injEq, decide_eq_decide] at heq
  unfold ds at h5 h5'
  have n1 : x.val ≠ y.val := fun h' => h1 (Fin.ext h')
  have n2 : x'.val ≠ y'.val := fun h' => h1' (Fin.ext h')
  obtain ⟨e1, e2⟩ := heq
  have a1 : x.val = x'.val ∧ y.val = y'.val := by omega
  exact Prod.ext (Fin.ext a1.1) (Fin.ext a1.2)

end MathlibExt.GraphTheory.HamiltonCyclePacking
