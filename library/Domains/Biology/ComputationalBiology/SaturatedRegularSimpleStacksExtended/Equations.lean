/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Decomp

/-!
# The generating-function equations for saturated stacks

With $N$ the generating function of stacks without visible vertices, $S$ that of saturated
stacks and $s = z + z^2$, the decompositions of `Decomp` give

$$N = 1 + yz^2(S-1)N, \qquad S = N + sN^2, \qquad N_{\text{last}} = (1+z)N.$$

## Main results

* `gf_isN_eq`, `gf_isS_eq`, `gf_isNlast_eq`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries

/-! ### Classes of single intervals -/

/-- The generating function of a class consisting of the empty set of arcs on an interval of
one fixed length. -/
private theorem gf_of_point {P : Cls} {m : ℕ} (hP : ∀ L D, (P 0 L D ↔ L = m ∧ D = ∅)) :
    gf P = C (zz ^ m) := by
  classical
  have hcnt : ∀ L k, cnt P 0 L k = if L = m ∧ k = 0 then 1 else 0 := by
    intro L k
    unfold cnt
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨∅, ?_⟩
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hP', -⟩
        exact ((hP L D).mp hP').2
      · rintro rfl
        exact ⟨Finset.empty_subset _, (hP L ∅).mpr ⟨h.1, rfl⟩, by simp [h.2]⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro D - ⟨hP', hk⟩
      obtain ⟨hL, rfl⟩ := (hP L D).mp hP'
      rw [Finset.card_empty] at hk
      exact h ⟨hL, hk.symm⟩
  refine gf_ext fun k L => ?_
  rw [coeff_gf, hcnt, coeff_C]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl, zz, coeff_X_pow]
    by_cases hL : L = m
    · rw [ite_eq_left ⟨hL, rfl⟩, ite_eq_left hL]
      norm_num
    · rw [ite_eq_right (by simp [hL]), ite_eq_right hL]
      norm_num
  · rw [ite_eq_right (by simp [hk]), ite_eq_right hk]
    simp

private theorem gf_emp : gf Emp = 1 := by
  have h := gf_of_point (P := Emp) (m := 0)
    fun L D => ⟨fun h => ⟨by have := h.1; omega, h.2⟩, fun h => ⟨by have := h.1; omega, h.2⟩⟩
  rwa [pow_zero, map_one] at h

private theorem gf_pt1 : gf Pt1 = C zz := by
  have h := gf_of_point (P := Pt1) (m := 1)
    fun L D => ⟨fun h => ⟨by have := h.1; omega, h.2⟩, fun h => ⟨by have := h.1; omega, h.2⟩⟩
  rwa [pow_one] at h

private theorem gf_pt2 : gf Pt2 = C (zz ^ 2) :=
  gf_of_point (P := Pt2) (m := 2)
    fun L D => ⟨fun h => ⟨by have := h.1; omega, h.2⟩, fun h => ⟨by have := h.1; omega, h.2⟩⟩

theorem gf_or_pt : gf (Or Pt1 Pt2) = C sz := by
  rw [gf_or (fun a b D h1 h2 => by
    have := h1.1
    have := h2.1
    omega), gf_pt1, gf_pt2, sz, map_add]

/-! ### The cut of a concatenation is unique -/

/-- **A wrapped class contains the arc spanning its interval.**

Source: derived here. -/
theorem wrap_arc_mem {P : Cls} {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : Wrap P a b D) :
    (a, b - 1) ∈ D ∧ a + 3 ≤ b := by
  obtain ⟨D', hab, -, rfl, -⟩ := h
  exact ⟨Finset.mem_insert_self _ _, hab⟩

/-- Wrapping an internally saturated stack without two visible vertices at distance at least `2`,
that is, a stack of the class `IsS`, gives an internally saturated stack. -/
private theorem wrap_base {P : Cls} {a b : ℕ} {D : Finset (ℕ × ℕ)}
    (hPbase : ∀ a b D, P a b D → Base a b D)
    (hPvis : ∀ a b D, P a b D → ∀ u v, Vis a b D u → Vis a b D v → u + 2 ≤ v → False)
    (h : Wrap P a b D) : Base a b D := by
  obtain ⟨D', hab, hD', rfl, hP⟩ := h
  exact (base_insert_iff hab hD').mpr ⟨hPbase _ _ _ hP, hPvis _ _ _ hP⟩

private theorem cutUnique_wrap {P Q : Cls} (hPbase : ∀ a b D, P a b D → Base a b D)
    (hPvis : ∀ a b D, P a b D → ∀ u v, Vis a b D u → Vis a b D v → u + 2 ≤ v → False) :
    CutUnique (Wrap P) Q := by
  intro a b c c' D₁ D₂ D₁' D₂' hac hcb hac' hc'b h₁ h₂ h₁' h₂' hP hQ' hP' hQ'' heq
  obtain ⟨hmem, hc3⟩ := wrap_arc_mem hP
  obtain ⟨hmem', hc3'⟩ := wrap_arc_mem hP'
  have hb' : Base a c' D₁' := wrap_base hPbase hPvis hP'
  have h1 : (a, c - 1) ∈ D₁' := by
    have : (a, c - 1) ∈ D₁' ∪ D₂' := heq ▸ Finset.mem_union_left _ hmem
    rcases Finset.mem_union.mp this with h | h
    · exact h
    · have := mem_box.mp (h₂' h)
      omega
  by_contra hne
  have := hb'.2.2.1 _ h1 _ hmem' (by
    intro he
    simp only [Prod.mk.injEq] at he
    omega)
  simp only at this
  omega

/-- In a concatenation of a stack of the class `IsN` on the left and a stack with a visible first
vertex on the right, the cut is the smallest visible vertex. -/
private theorem vis_cut {Q : Cls} {a b c : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}
    (hQvis : ∀ a b D, Q a b D → a < b ∧ Vis a b D a) (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : D₁ ⊆ box a c) (h₂ : D₂ ⊆ box c b) (hN : IsN a c D₁) (hQ : Q c b D₂) :
    Vis a b (D₁ ∪ D₂) c ∧ ∀ w, Vis a b (D₁ ∪ D₂) w → c ≤ w := by
  obtain ⟨hcb', hvis⟩ := hQvis _ _ _ hQ
  refine ⟨(vis_union_iff hac hcb h₁ h₂ c).mpr (_root_.Or.inr hvis), fun w hw => ?_⟩
  rcases (vis_union_iff hac hcb h₁ h₂ w).mp hw with h | h
  · exact absurd h (hN.2 w)
  · exact h.1

theorem cutUnique_isN {Q : Cls} (hQvis : ∀ a b D, Q a b D → a < b ∧ Vis a b D a) :
    CutUnique IsN Q := by
  intro a b c c' D₁ D₂ D₁' D₂' hac hcb hac' hc'b h₁ h₂ h₁' h₂' hN hQ hN' hQ' heq
  obtain ⟨hv1, hm1⟩ := vis_cut hQvis hac hcb h₁ h₂ hN hQ
  obtain ⟨hv2, hm2⟩ := vis_cut hQvis hac' hc'b h₁' h₂' hN' hQ'
  rw [← heq] at hv2 hm2
  exact le_antisymm (hm1 c' hv2) (hm2 c hv1)

/-- The first vertex of the middle group is visible. -/
private theorem vis_first_group {a b : ℕ} {D : Finset (ℕ × ℕ)}
    (h : Concat (Or Pt1 Pt2) IsN a b D) : a < b ∧ Vis a b D a := by
  obtain ⟨d, Dm, D₂, had, hdb, hm, h₂, rfl, hPt, hN⟩ := h
  have hme : Dm = ∅ := by
    rcases hPt with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hd : d = a + 1 ∨ d = a + 2 := by
    rcases hPt with ⟨h, -⟩ | ⟨h, -⟩
    · exact _root_.Or.inl h
    · exact _root_.Or.inr h
  subst hme
  refine ⟨by omega, le_rfl, by omega, ?_, ?_⟩
  · intro p hp
    rw [Finset.empty_union] at hp
    have := mem_box.mp (h₂ hp)
    omega
  · rintro ⟨p, hp, hp1, hp2⟩
    rw [Finset.empty_union] at hp
    have := mem_box.mp (h₂ hp)
    omega

private theorem cutUnique_group : CutUnique (Or Pt1 Pt2) IsN := by
  intro a b c c' Dm D₂ Dm' D₂' hac hcb hac' hc'b hm h₂ hm' h₂' hPt hN hPt' hN' heq
  have hme : Dm = ∅ := by
    rcases hPt with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hme' : Dm' = ∅ := by
    rcases hPt' with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  subst hme
  subst hme'
  rw [Finset.empty_union, Finset.empty_union] at heq
  subst heq
  have hd : c = a + 1 ∨ c = a + 2 := by
    rcases hPt with ⟨h, -⟩ | ⟨h, -⟩
    · exact _root_.Or.inl h
    · exact _root_.Or.inr h
  have hd' : c' = a + 1 ∨ c' = a + 2 := by
    rcases hPt' with ⟨h, -⟩ | ⟨h, -⟩
    · exact _root_.Or.inl h
    · exact _root_.Or.inr h
  -- if the cuts differed, the vertex `a + 1` would be visible on the longer side
  have key : ∀ e e' : ℕ, e = a + 1 → e' = a + 2 → IsN e b D₂ → D₂ ⊆ box e' b → e' ≤ b → False := by
    intro e e' he he' hNe hsub hle
    refine hNe.2 (a + 1) ⟨by omega, by omega, fun p hp => ?_, ?_⟩
    · have := mem_box.mp (hsub hp)
      omega
    · rintro ⟨p, hp, hp1, hp2⟩
      have := mem_box.mp (hsub hp)
      omega
  rcases hd with hd | hd <;> rcases hd' with hd' | hd' <;> try omega
  · exact absurd (key c c' hd hd' hN (hd' ▸ h₂') (by omega)) (by simp)
  · exact absurd (key c' c hd' hd hN' (hd ▸ h₂) (by omega)) (by simp)

private theorem cutUnique_pt1 {P : Cls} : CutUnique P Pt1 := by
  intro a b c c' D₁ D₂ D₁' D₂' hac hcb hac' hc'b h₁ h₂ h₁' h₂' hP hQ hP' hQ' heq
  have := hQ.1
  have := hQ'.1
  omega

/-! ### The equations -/

/-- Classes with the same sets have the same generating function. -/
private theorem gf_congr {P Q : Cls} (h : ∀ a b D, P a b D ↔ Q a b D) : gf P = gf Q := by
  classical
  refine gf_ext fun k L => ?_
  rw [coeff_gf, coeff_gf]
  unfold cnt
  congr 2
  exact Finset.filter_congr fun D _ => by rw [h]


private theorem base_of_isS {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsS a b D) : Base a b D := h.1

/-- **The equation for stacks without visible vertices.**

Source: derived here. -/
theorem gf_isN_eq : gf IsN = 1 + X * C (zz ^ 2) * (gf IsS - 1) * gf IsN := by
  have hiff : ∀ a b D, IsN a b D ↔ Or Emp (Concat (Wrap IsS) IsN) a b D := isN_iff
  have hgf : gf IsN = gf (Or Emp (Concat (Wrap IsS) IsN)) := gf_congr hiff
  conv_lhs => rw [hgf]
  rw [gf_or, gf_concat shiftInv_isN (cutUnique_wrap (fun _ _ _ h => h.1)
    (fun _ _ _ h => h.2)), gf_wrap shiftInv_isS (isS_empty_empty 0),
    gf_emp]
  intro a b D hE hC
  obtain ⟨c, D₁, D₂, hac, hcb, -, -, -, hW, -⟩ := hC
  obtain ⟨-, hc3⟩ := wrap_arc_mem hW
  have := hE.1
  omega

/-- **The equation for saturated stacks.**

Source: derived here. -/
theorem gf_isS_eq : gf IsS = gf IsN + C sz * gf IsN ^ 2 := by
  have hiff : ∀ a b D, IsS a b D ↔ Or IsN (Concat IsN (Concat (Or Pt1 Pt2) IsN)) a b D := isS_iff
  have hgf : gf IsS = gf (Or IsN (Concat IsN (Concat (Or Pt1 Pt2) IsN))) := gf_congr hiff
  conv_lhs => rw [hgf]
  rw [gf_or, gf_concat (ShiftInv.concat (ShiftInv.or shiftInv_pt1 shiftInv_pt2) shiftInv_isN)
    (cutUnique_isN fun _ _ _ h => vis_first_group h),
    gf_concat shiftInv_isN cutUnique_group, gf_or_pt]
  · ring
  · intro a b D hN hC
    obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hN', hQ⟩ := hC
    obtain ⟨hv, -⟩ := vis_cut (fun _ _ _ h => vis_first_group h) hac hcb h₁ h₂ hN' hQ
    exact hN.2 _ hv

/-- **The equation for stacks whose last vertex may be visible.**

Source: derived here. -/
theorem gf_isNlast_eq : gf IsNlast = gf IsN + gf IsN * C zz := by
  have hiff : ∀ a b D, IsNlast a b D ↔ Or IsN (Concat IsN Pt1) a b D := isNlast_iff
  have hgf : gf IsNlast = gf (Or IsN (Concat IsN Pt1)) := gf_congr hiff
  conv_lhs => rw [hgf]
  rw [gf_or, gf_concat shiftInv_pt1 cutUnique_pt1, gf_pt1]
  intro a b D hN hC
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hN', hPt⟩ := hC
  obtain ⟨hb, rfl⟩ := hPt
  refine hN.2 c ((vis_union_iff hac hcb h₁ (by simp) c).mpr (_root_.Or.inr ?_))
  refine ⟨le_rfl, by omega, fun p hp => by simp at hp, ?_⟩
  rintro ⟨p, hp, -⟩
  simp at hp

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
