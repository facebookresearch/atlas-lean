/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Pairs

/-!
# A generating pair in prescribed coordinates
-/

@[expose] public section

namespace HeinekenWitness

private theorem inc_mem_flag {x : P} {i : ℕ} : embedP x ∈ flag i ↔
    (2 ≤ 6-i → red x.t = 0) ∧ (3 ≤ 6-i → x.b = 0) ∧ (4 ≤ 6-i → x.d = 0) ∧
    (5 ≤ 6-i → x.e = 0) ∧ (6 ≤ 6-i → x.t = 0) := by
  change Same (6-i) ⟨x, 1⟩ (⟨⟨0, 0, 0, 0⟩, 1⟩ : H) ↔ _
  simp [Same]

private theorem all_layers {S : Subgroup H}
    (h : ∀ i < 5, ∃ w ∈ S, w ∈ flag (i + 1) ∧ w ∉ flag i) : flag 5 ≤ S := by
  suffices ∀ j ≤ 5, flag j ≤ S by exact this 5 le_rfl
  intro j
  induction j with
  | zero => simp [flag_zero]
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hnext, hprev⟩ := h j (by omega)
    have hs : flag j < flag (j + 1) ⊓ S := lt_of_le_not_ge
      (le_inf (flag_le j) (ih (by omega))) fun hle => hprev (hle ⟨hnext, hw⟩)
    by_contra hn
    have ht : flag (j + 1) ⊓ S < flag (j + 1) := lt_of_le_not_ge inf_le_left fun hle =>
      hn (hle.trans inf_le_right)
    have h₀ := depth_lt hs
    have h₁ := depth_lt ht
    have h₂ := depth_gap j (by omega)
    omega

/-- Two elements with the prescribed first and reduced long coordinates generate `P`. -/
theorem normalized_generate {u v : P} (hu : red u.t = 0) (hb : u.b = 2) (hv : red v.t = 1)
    (K : Subgroup P) (huk : u ∈ K) (hvk : v ∈ K) : K = ⊤ := by
  have hδ {x : P} (hx : x ∈ K) (hr : red x.t = 0) : diff x ∈ K := by
    rw [← delta_formula x v hr hv]
    exact K.mul_mem (K.inv_mem (K.mul_mem hvk hx)) (K.mul_mem hx hvk)
  have hd := hδ huk hu
  have he := hδ hd (red_central _)
  have hz : zP 1 ∈ K := (long_iff (v := v)).2 hv ▸ K.pow_mem hvk 11
  have hflag : flag 5 ≤ K.map embedP := by
    apply all_layers
    intro i hi
    interval_cases i
    · exact ⟨embedP (zP 1), ⟨_, hz, rfl⟩, by decide, by decide⟩
    · refine ⟨embedP (diff (diff u)), ⟨_, he, rfl⟩, ?_⟩
      simp [inc_mem_flag, diff, hb, show (2 : F) * 2 ≠ 0 by decide]
    · refine ⟨embedP (diff u), ⟨_, hd, rfl⟩, ?_⟩
      simp [inc_mem_flag, diff, hb, show (2 : F) ≠ 0 by decide]
    · refine ⟨embedP u, ⟨_, huk, rfl⟩, ?_⟩
      simp [inc_mem_flag, hu, hb, show (2 : F) ≠ 0 by decide]
    · refine ⟨embedP v, ⟨_, hvk, rfl⟩, ?_⟩
      simp [inc_mem_flag, hv, show (1 : F) ≠ 0 by decide]
  apply top_unique
  intro x _
  have hx : embedP x ∈ flag 5 := by simp [inc_mem_flag]
  obtain ⟨y, hy, hxy⟩ := hflag hx
  exact SemidirectProduct.inl_injective hxy ▸ hy

end HeinekenWitness
