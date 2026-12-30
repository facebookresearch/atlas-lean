/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Rectangles
public import MathlibExt.Combinatorics.StanleyStembridge.CutBoundaries
import Mathlib.Data.Finset.Max

/-!
# Finding a rectangle outside the parabolic boundary

Among the cut values `v > 0` attained across a flat step at indices `v - 1, v`, the largest one
has no cut separating the interior of its plateau. Its maximal downward displacement is limited
by the preceding cut and by the start of that flat step.
-/

namespace StanleyStembridge.Hessenberg

variable {n : ℕ} {e : Hessenberg n}

private def admissible (e : Hessenberg n) (v : ℕ) : Prop :=
  (∃ k, e.cut k = v) ∧ 0 < v ∧ e.value (v - 1) = e.value v

private theorem exists_admissible (h : ¬ e.Parabolic) : ∃ v, admissible e v := by
  classical
  have ex : ∃ v, (∃ k, e.cut k = v) ∧ e.value v < v := by
    simp only [Parabolic, not_forall] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨_, ⟨k, rfl⟩, lt_of_le_of_ne (e.value_le_index _) hk⟩
  let v := Nat.find ex
  obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.find_spec ex
  have hv : e.value v < v := hlt
  have hvn : v < n := lt_of_eq_of_lt hk.symm ((e.bound k).trans_lt k.isLt)
  refine ⟨v, ⟨k, hk⟩, by omega, ?_⟩
  have hm : e.value (v - 1) ≤ e.value v := e.monotone_value (Nat.sub_le ..)
  by_contra hne
  let w := e.value v
  have hw : e.value w < w := (e.monotone_value (show w ≤ v - 1 by dsimp [w]; omega)).trans_lt
    (lt_of_le_of_ne hm hne)
  have hwatt : ∃ j, e.cut j = w := ⟨⟨v, hvn⟩, by simp [w, value, hvn]⟩
  exact (Nat.find_min ex (show w < v from hv)) ⟨hwatt, hw⟩

/-- A nonparabolic cut has a rectangle with maximal downward displacement, whose lower
endpoint is the larger of the preceding cut and the first index with value `e.value s.v`. -/
public theorem exists_maximal_rectangle (h : ¬ e.Parabolic) : ∃ s : Rectangle e,
    s.bottom = max (e.value (s.left - 1)) (e.start (e.value s.v)) := by
  classical
  obtain ⟨w, hw⟩ := exists_admissible h
  have hn {v : ℕ} (hv : admissible e v) : v < n := by
    obtain ⟨k, rfl⟩ := hv.1
    exact (e.bound k).trans_lt k.isLt
  let S := (Finset.range n).filter (admissible e)
  have hmem {v : ℕ} (hv : admissible e v) : v ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hn hv), hv⟩
  obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image S id ⟨w, hmem hw⟩
  have hv : admissible e v := (Finset.mem_filter.mp hvS).2
  obtain ⟨⟨k, hk⟩, hpos, hflat⟩ := hv
  have hvn : v < n := lt_of_eq_of_lt hk.symm ((e.bound k).trans_lt k.isLt)
  let i := e.start v
  let j := e.above v
  let b := max (e.value (i - 1)) (e.start (e.value v))
  have I (t : ℕ) : e.value t < v ↔ t < i := value_lt_iff hvn.le
  have J (t : ℕ) : e.value t ≤ v ↔ t < j := value_le_iff hvn
  have hkv : e.value k = v := (value_val e k).trans hk
  have hik : i ≤ k.val := le_of_not_gt fun ht => (I _).mpr ht |>.ne hkv
  have hkj : k.val < j := (J _).mp hkv.le
  have hvv : e.value v < v := hflat ▸ lt_of_le_of_lt (e.value_le_index (v - 1)) (by omega)
  have hvi : v < i := (I _).mp hvv
  have hi₁ : e.value (i - 1) < v := (I _).mpr (by omega)
  have Hw (t : ℕ) : e.value t < e.value v ↔ t < e.start (e.value v) := value_lt_iff (by omega)
  have hi₂ : e.start (e.value v) ≤ v - 1 := le_of_not_gt fun ht => (Hw _).mpr ht |>.ne hflat
  have hb : b < v := max_lt hi₁ (by omega)
  have hleft : e.value (i - 1) ≤ b := Nat.le_max_left ..
  have hbottom : e.start (e.value v) ≤ b := Nat.le_max_right ..
  have plateau {t : ℕ} (h₁ : i ≤ t) (h₂ : t < j) : e.value t = v :=
    le_antisymm ((J t).mpr h₂) (le_of_not_gt fun ht => h₁.not_gt ((I t).mp ht))
  refine ⟨⟨i, j, v, b, by omega, e.above_le v, hb, hvi, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro t ht
    rw [← value_val]
    exact (e.monotone_value (show t.val ≤ i - 1 by omega)).trans hleft
  · intro t h₁ h₂
    exact (value_val e t).symm.trans (plateau h₁ h₂)
  · intro t ht
    rw [← value_val]
    exact lt_of_not_ge fun hh => ht.not_gt ((J t).mp hh)
  · rintro t ⟨ht, ht'⟩
    have had : admissible e (e.cut t) := ⟨⟨t, rfl⟩, by omega,
      (plateau (t := e.cut t - 1) (by omega) (by omega)).trans (plateau ht.le ht').symm⟩
    have he : e.cut t ≤ v := hmax _ (hmem had)
    omega
  · intro t u ht htv hu huv
    have eqv (z : Fin n) (hz : b ≤ z.val) (hzv : z.val ≤ v) : e.value z = e.value v :=
      le_antisymm (e.monotone_value hzv) (le_of_not_gt fun hh =>
        (hbottom.trans hz).not_gt ((Hw z).mp hh))
    simpa only [value_val] using (eqv t ht htv).trans (eqv u hu huv).symm

end StanleyStembridge.Hessenberg
