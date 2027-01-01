/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Counting
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Assembly

/-!
# The generating function of saturated extended stacks

The generating function of each primary component type is computed from the generating functions of
its parts. Counted with their reflections, that is, with types $A_1$, $A_2$ and $A_3$ taken twice,
the types add up to the series `stackE N S` of Guo, Jin, Sun and Weng minus $yz^2$: type $A_4$ has
the generating function $yz^2(N-1)$, not $yz^2N$, because an interval with two vertices has no arc
of length at least `2`.

## Main results

* `gf_famA1`, ..., `gf_famA6`: the generating function of each type.
* `gf_sum_eq`: with types $A_1$, $A_2$ and $A_3$ taken twice, the types add up to
  `stackE (gf IsN) (gf IsS) - X * C (zz ^ 2)`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! ### Uniqueness of the cut -/

/-- **The cut is unique when the left class spans its interval.** -/
private theorem cutUnique_left_span {P Q : Cls} (hP : ∀ a c D, P a c D → (a, c - 1) ∈ D ∧ a < c)
    (_hQ : ∀ c b D, Q c b D → D ⊆ box c b) : CutUnique P Q := by
  intro a b c c' D₁ D₂ D₁' D₂' hac hcb hac' hc'b h₁ h₂ h₁' h₂' hp hq hp' hq' heq
  have key : ∀ e e' (E₁ E₂ E₁' E₂' : Finset (ℕ × ℕ)), E₁ ⊆ box a e → E₂ ⊆ box e b →
      E₁' ⊆ box a e' → P a e E₁ → P a e' E₁' → E₁ ∪ E₂ = E₁' ∪ E₂' → e < e' → False := by
    intro e e' E₁ E₂ E₁' E₂' g₁ g₂ g₁' hpe hp'' hequ hlt
    have hae0 := (hP a e E₁ hpe).2
    obtain ⟨hmem, hae⟩ := hP a e' E₁' hp''
    have : (a, e' - 1) ∈ E₁ ∪ E₂ := by
      rw [hequ]
      exact Finset.mem_union_left _ hmem
    rcases Finset.mem_union.mp this with h | h
    · have := mem_box.mp (g₁ h)
      simp only at this
      omega
    · have := mem_box.mp (g₂ h)
      simp only at this
      have := (hP a e' E₁' hp'').2
      omega
  rcases Nat.lt_trichotomy c c' with hlt | he | hgt
  · exact absurd (key c c' D₁ D₂ D₁' D₂' h₁ h₂ h₁' hp hp' heq hlt) (by simp)
  · exact he
  · exact absurd (key c' c D₁' D₂' D₁ D₂ h₁' h₂' h₁ hp' hp heq.symm hgt) (by simp)

/-- **The cut is unique when the right class spans its interval.** -/
private theorem cutUnique_right_span {P Q : Cls} (_hP : ∀ a c D, P a c D → D ⊆ box a c)
    (hQ : ∀ c b D, Q c b D → (c, b - 1) ∈ D ∧ c + 3 ≤ b) : CutUnique P Q := by
  intro a b c c' D₁ D₂ D₁' D₂' hac hcb hac' hc'b h₁ h₂ h₁' h₂' hp hq hp' hq' heq
  have key : ∀ e e' (E₁ E₂ E₁' E₂' : Finset (ℕ × ℕ)), E₁ ⊆ box a e → E₂ ⊆ box e b →
      E₁' ⊆ box a e' → E₂' ⊆ box e' b → Q e b E₂ → Q e' b E₂' → E₁ ∪ E₂ = E₁' ∪ E₂' →
      e < e' → False := by
    intro e e' E₁ E₂ E₁' E₂' g₁ g₂ g₁' g₂' hq₂ hq₂' hequ hlt
    obtain ⟨hmem, hbe⟩ := hQ e b E₂ hq₂
    obtain ⟨-, hbe'⟩ := hQ e' b E₂' hq₂'
    have : (e, b - 1) ∈ E₁' ∪ E₂' := by
      rw [← hequ]
      exact Finset.mem_union_right _ hmem
    rcases Finset.mem_union.mp this with h | h
    · have := mem_box.mp (g₁' h)
      simp only at this
      omega
    · have := mem_box.mp (g₂' h)
      simp only at this
      omega
  rcases Nat.lt_trichotomy c c' with hlt | he | hgt
  · exact absurd (key c c' D₁ D₂ D₁' D₂' h₁ h₂ h₁' h₂' hq hq' heq hlt) (by simp)
  · exact he
  · exact absurd (key c' c D₁' D₂' D₁ D₂ h₁' h₂' h₁ h₂ hq' hq heq.symm hgt) (by simp)

/-! ### Shift invariance of the types -/

private theorem shiftInv_blk : ShiftInv Blk := ShiftInv.wrap shiftInv_isS

private theorem shiftInv_leftTwo : ShiftInv LeftTwo :=
  ShiftInv.wrapL (ShiftInv.concat shiftInv_blk shiftInv_isS)

private theorem shiftInv_rightTwo : ShiftInv RightTwo :=
  ShiftInv.wrapR (ShiftInv.concat shiftInv_isS shiftInv_blk)

private theorem shiftInv_group : ShiftInv (Or Pt1 Pt2) := ShiftInv.or shiftInv_pt1 shiftInv_pt2

/-! ### The generating functions -/

/-- The first vertex of a group is visible. -/
private theorem vis_group {c b : ℕ} {D : Finset (ℕ × ℕ)} (h : Or Pt1 Pt2 c b D) :
    c < b ∧ Vis c b D c := by
  have h' : Pt1 c b D ∨ Pt2 c b D := h
  have hD : D = ∅ := by
    rcases h' with ⟨-, he⟩ | ⟨-, he⟩ <;> exact he
  have hcb : b = c + 1 ∨ b = c + 2 := by
    rcases h' with ⟨he, -⟩ | ⟨he, -⟩
    · exact _root_.Or.inl he
    · exact _root_.Or.inr he
  subst hD
  refine ⟨by omega, le_rfl, by omega, fun p hp => absurd hp (by simp), ?_⟩
  rintro ⟨p, hp, -⟩
  exact absurd hp (by simp)

/-- A class wrapped with a shared right end contains the arc spanning its interval. -/
private theorem wrapR_arc_mem {P : Cls} {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : WrapR P a b D) :
    (a, b - 1) ∈ D ∧ a + 3 ≤ b := by
  obtain ⟨D', hab, -, rfl, -⟩ := h
  exact ⟨Finset.mem_insert_self _ _, hab⟩

/-- The outer arc of `LeftTwo` spans the interval. -/
private theorem leftTwo_span {a c : ℕ} {D : Finset (ℕ × ℕ)} (h : LeftTwo a c D) :
    (a, c - 1) ∈ D ∧ a < c := by
  obtain ⟨h1, -, -, -, -, -, -, -, h9⟩ := leftTwo_props h
  exact ⟨h9, by omega⟩

/-- A concatenation lies in the box of its interval. -/
private theorem concat_subset {P Q : Cls} {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : Concat P Q a b D) :
    D ⊆ box a b := by
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, -, -⟩ := h
  intro p hp
  rcases Finset.mem_union.mp hp with hp' | hp'
  · exact box_mono le_rfl hcb (h₁ hp')
  · exact box_mono hac le_rfl (h₂ hp')

/-- The generating function of a block. -/
private theorem gf_blk : gf Blk = X * C (zz ^ 2) * (gf IsS - 1) :=
  gf_wrap shiftInv_isS (isS_empty_empty 0)

private theorem blk_span {a c : ℕ} {D : Finset (ℕ × ℕ)} (h : Blk a c D)
    : (a, c - 1) ∈ D ∧ a < c := by
  obtain ⟨h1, h2, h3⟩ := blk_bounds h
  exact ⟨h2, by omega⟩

private theorem blk_span' {a c : ℕ} {D : Finset (ℕ × ℕ)} (h : Blk a c D) :
    (a, c - 1) ∈ D ∧ a + 3 ≤ c := by
  obtain ⟨h1, h2, h3⟩ := blk_bounds h
  exact ⟨h2, h1⟩

private theorem cu_blk_left {Q : Cls} (hQ : ∀ c b D, Q c b D → D ⊆ box c b) : CutUnique Blk Q :=
  cutUnique_left_span (fun _ _ _ h => blk_span h) hQ

private theorem cu_leftTwo {Q : Cls} (hQ : ∀ c b D, Q c b D → D ⊆ box c b) : CutUnique LeftTwo Q :=
  cutUnique_left_span (fun _ _ _ h => leftTwo_span h) hQ

/-- The generating function of two arcs at the left terminal. -/
private theorem gf_leftTwo : gf LeftTwo = X * C (zz ^ 1) * (gf Blk * gf IsS) := by
  change gf (WrapL (Concat Blk IsS)) = _
  rw [gf_wrapL (van_concat_left (van_wrap (P := IsS)) : Van 3 (Concat Blk _)),
    gf_concat shiftInv_isS (cu_blk_left (fun _ _ _ h => h.1.1))]

/-- The generating function of two arcs at the right terminal. -/
private theorem gf_rightTwo : gf RightTwo = X * C (zz ^ 1) * (gf IsS * gf Blk) := by
  change gf (WrapR (Concat IsS Blk)) = _
  rw [gf_wrapR (ShiftInv.concat shiftInv_isS shiftInv_blk)
      (van_concat_right (van_wrap (P := IsS)) shiftInv_blk : Van 3 (Concat _ Blk)),
    gf_concat shiftInv_blk (cutUnique_right_span (fun _ _ _ h => h.1.1)
      (fun _ _ _ h => blk_span' h))]

/-- **Type $A_1$.** -/
private theorem gf_famA1 : gf FamA1 = gf LeftTwo * (gf IsN * C sz) := by
  change gf (Concat LeftTwo (Concat IsN (Or Pt1 Pt2))) = _
  rw [gf_concat (ShiftInv.concat shiftInv_isN shiftInv_group)
      (cu_leftTwo (fun _ _ _ h => concat_subset h)),
    gf_concat shiftInv_group (cutUnique_isN (fun _ _ _ h => vis_group h)), gf_or_pt]

/-- **Type $A_2$.** -/
private theorem gf_famA2 : gf FamA2 = X * C (zz ^ 1) * (gf Blk * gf IsNlast) := by
  change gf (WrapL (Concat Blk IsNlast)) = _
  rw [gf_wrapL (van_concat_left (van_wrap (P := IsS)) : Van 3 (Concat Blk _)),
    gf_concat shiftInv_isNlast (cu_blk_left (fun _ _ _ h => h.1.1))]

/-- **Type $A_3$.** -/
private theorem gf_famA3 : gf FamA3 = gf LeftTwo * (gf IsN * gf (Wrap IsNlast)) := by
  change gf (Concat LeftTwo (Concat IsN (Wrap IsNlast))) = _
  rw [gf_concat (ShiftInv.concat shiftInv_isN (ShiftInv.wrap shiftInv_isNlast))
      (cu_leftTwo (fun _ _ _ h => concat_subset h)),
    gf_concat (ShiftInv.wrap shiftInv_isNlast)
      (cutUnique_right_span (fun _ _ _ h => h.1.1) (fun _ _ _ h => wrap_arc_mem h))]

/-- **Type $A_4$.** -/
private theorem gf_famA4 : gf FamA4 = X * C (zz ^ 2) * (gf IsN - 1) :=
  gf_wrap shiftInv_isN (isN_empty_empty 0)

/-- **Type $A_6$.** -/
private theorem gf_famA6 : gf FamA6 = gf LeftTwo * (gf IsS * gf RightTwo) := by
  change gf (Concat LeftTwo (Concat IsS RightTwo)) = _
  rw [gf_concat (ShiftInv.concat shiftInv_isS shiftInv_rightTwo)
      (cu_leftTwo (fun _ _ _ h => concat_subset h)),
    gf_concat shiftInv_rightTwo (cutUnique_right_span (fun _ _ _ h => h.1.1)
      (fun _ _ _ h => wrapR_arc_mem h))]

/-- **Type $A_5$.** -/
private theorem gf_famA5 : gf FamA5 = X * (gf Blk * (gf IsS * gf Blk)) := by
  change gf (WrapLR (Concat Blk (Concat IsS Blk))) = _
  rw [gf_wrapLR ?_ (van_concat_left (van_wrap (P := IsS)) : Van 3 (Concat Blk _)),
    gf_concat (ShiftInv.concat shiftInv_isS shiftInv_blk)
      (cu_blk_left (fun _ _ _ h => concat_subset h)),
    gf_concat shiftInv_blk (cutUnique_right_span (fun _ _ _ h => h.1.1)
      (fun _ _ _ h => blk_span' h))]
  intro a b D h
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hB, hR⟩ := h
  obtain ⟨d, E₁, E₂, hcd, hdb, g₁, g₂, rfl, hS, hB₂⟩ := hR
  obtain ⟨hd3, -, -⟩ := blk_bounds hB₂
  obtain ⟨hc3, -, -⟩ := blk_bounds hB
  intro hm
  rcases Finset.mem_union.mp hm with hm' | hm'
  · have := mem_box.mp (h₁ hm')
    simp only at this
    omega
  rcases Finset.mem_union.mp hm' with hm'' | hm''
  · have := mem_box.mp (g₁ hm'')
    simp only at this
    omega
  · have := mem_box.mp (g₂ hm'')
    simp only at this
    omega

/-! ### The sum over the types -/

/-- **The six types give the series of Guo, Jin, Sun and Weng minus $yz^2$.** The first three types
`FamA1`, `FamA2`, `FamA3` count twice, the other three once. The term $yz^2$ that is subtracted
would count an arc with an empty interior. -/
private theorem gf_sum_eq :
    gf FamA1 + gf FamA1 + gf FamA2 + gf FamA2 + gf FamA3 + gf FamA3 + gf FamA4 + gf FamA5 +
      gf FamA6 = stackE (gf IsN) (gf IsS) - X * C (zz ^ 2) := by
  have hNl : gf (Wrap IsNlast) = X * C (zz ^ 2) * (gf IsNlast - 1) :=
    gf_wrap shiftInv_isNlast (isNlast_empty_empty 0)
  rw [gf_famA1, gf_famA2, gf_famA3, gf_famA4, gf_famA5, gf_famA6, gf_leftTwo, gf_rightTwo,
    hNl, gf_isNlast_eq, gf_blk, stackE, sz]
  simp only [map_add, map_pow, map_one]
  ring

/-- **The number of saturated extended stacks as a coefficient.** -/
private theorem cnt_esatC_coeff {n k : ℕ} (hn : 6 ≤ n) (hk : 3 ≤ k) :
    (cnt ESatC 1 (n + 1) k : ℚ) = coeff n (coeff k (stackE (gf IsN) (gf IsS))) := by
  have hshift : ∀ P : Cls, ShiftInv P → (cnt P 1 (n + 1) k : ℚ) = coeff n (coeff k (gf P)) := by
    intro P hP
    rw [cnt_eq_cnt_zero hP (by omega) k, coeff_gf, Nat.add_sub_cancel]
  rw [cnt_esatC_eq (by omega) k]
  push_cast
  rw [hshift FamA1 (ShiftInv.concat shiftInv_leftTwo
      (ShiftInv.concat shiftInv_isN shiftInv_group)),
    hshift FamA2 (ShiftInv.wrapL (ShiftInv.concat shiftInv_blk shiftInv_isNlast)),
    hshift FamA3 (ShiftInv.concat shiftInv_leftTwo
      (ShiftInv.concat shiftInv_isN (ShiftInv.wrap shiftInv_isNlast))),
    hshift FamA4 (ShiftInv.wrap shiftInv_isN),
    hshift FamA5 (ShiftInv.wrapLR (ShiftInv.concat shiftInv_blk
      (ShiftInv.concat shiftInv_isS shiftInv_blk))),
    hshift FamA6 (ShiftInv.concat shiftInv_leftTwo
      (ShiftInv.concat shiftInv_isS shiftInv_rightTwo))]
  have hsum := congrArg (fun F => coeff n (coeff k F)) gf_sum_eq
  simp only [map_add, map_sub] at hsum
  have hzero : coeff n (coeff k (X * C (zz ^ 2) : (ℚ⟦X⟧)⟦X⟧)) = 0 := by
    rcases k with _ | k
    · rw [coeff_zero_X_mul', map_zero]
    · rw [coeff_X_mul, coeff_C, ite_eq_right_iff.mpr (fun he => absurd he (by omega)),
        map_zero]
  rw [hzero, sub_zero] at hsum
  rw [← hsum]
  ring

/-- **For `n ≥ 6` and `k ≥ 3`, the number of saturated extended stacks on an interval of length `n`
with `k` arcs is the formula of Guo, Jin, Sun and Weng.**

Source: derived here; `extendedFormula` is the formula of Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A
semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087 (2021),
Theorem 1, equation (1.3). -/
theorem cnt_esatC_eq_extendedFormula {n k : ℕ} (hn : 6 ≤ n) (hk : 3 ≤ k) :
    (cnt ESatC 1 (n + 1) k : ℚ) = extendedFormula n k := by
  rw [cnt_esatC_coeff hn hk]
  refine coeff_stackE_eq_extendedFormula (A := gf Blk) ?_ gf_isS_eq gf_blk (by omega) hk
  rw [gf_blk]
  conv_lhs => rw [gf_isN_eq]

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
