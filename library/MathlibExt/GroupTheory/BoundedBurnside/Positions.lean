/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Fixed
import Mathlib.Tactic

/-!
# Positions of crossed axes in the quotient distance
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

noncomputable def coord (ρ : ℝ) (x : Γ) (E : AxisId d n L) : ℝ :=
  ⨅ u : ax d E.1, dq d n L ρ x u

def Crossed {δ : ℝ} (H : LHyp d δ) (ρ : ℝ) (x y : Γ) (E : AxisId d n L) : Prop :=
  ∃ k ∈ rel d n L, ∃ a ∈ ax d (cj H k E).1, ∃ b ∈ ax d (cj H k E).1,
    30 * ρ ≤ tw d x y a b

def Earlier (ρ : ℝ) (x : Γ) (E F : AxisId d n L) : Prop :=
  ∃ u ∈ ax d E.1, ∃ v ∈ ax d F.1,
    coord ρ x E + 2 * ρ + dq d n L ρ u v ≤ coord ρ x F + 3

namespace Stage

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

omit hS in
theorem _root_.MathlibExt.GroupTheory.BoundedBurnside.SConst.rho_ge :
    10000 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]

theorem coord_le {E : AxisId d n L} (x : Γ) {u : Γ} (hu : u ∈ ax d E.1) :
    coord ρ x E ≤ dq d n L ρ x u :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact dq_nonneg hS.lhyp (by linarith [hC.rho_ge]) _ _⟩
    (⟨u, hu⟩ : ax d E.1)

omit hC in
theorem le_coord {E : AxisId d n L} {ρ c : ℝ} {x : Γ} (hc : Const n L Δ τ)
    (h : ∀ u ∈ ax d E.1, c ≤ dq d n L ρ x u) : c ≤ coord ρ x E := by
  have : Nonempty (ax d E.1) := (hS.ax_nonempty hc E.2).to_subtype
  exact le_ciInf fun u => h u u.2

theorem coord_mul (g x : Γ) (E : AxisId d n L) :
    coord ρ (g * x) (cj hS.lhyp g E) = coord ρ x E := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  apply le_antisymm
  · apply hS.le_coord hC.toConst
    intro u hu
    rw [← dq_mul H hρ g]
    exact hS.coord_le hC _ ((mem_ax_conjS H).2 hu)
  · apply hS.le_coord hC.toConst
    intro u hu
    rw [← dq_mul H hρ g⁻¹, inv_mul_cancel_left]
    exact hS.coord_le hC _ ((mem_ax_cj H).1 hu)

theorem coord_tri (x y : Γ) (E : AxisId d n L) :
    coord ρ x E ≤ dq d n L ρ x y + coord ρ y E := by
  rw [← sub_le_iff_le_add']
  apply hS.le_coord hC.toConst
  intro u hu
  linarith [hS.coord_le hC (E := E) x hu,
    dq_tri (n := n) (L := L) hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ) x y u]

theorem coord_rel {k : Γ} (hk : k ∈ rel d n L) (x : Γ) (E : AxisId d n L) :
    coord ρ x (cj hS.lhyp k E) = coord ρ x E := by
  have h := hS.dq_hyp hC
  have he := dq_rel_left hS.lhyp (by linarith [hC.rho_ge] : 0 ≤ ρ) hk x x
  rw [h.self] at he
  apply le_antisymm
  · have ht := hS.coord_tri hC x (k * x) (cj hS.lhyp k E)
    rw [h.symm, he, hS.coord_mul hC] at ht
    linarith
  · have ht := hS.coord_tri hC (k * x) x (cj hS.lhyp k E)
    rw [he, hS.coord_mul hC] at ht
    linarith

theorem coord_upper (x : Γ) {E F : AxisId d n L} {u v : Γ} (hu : u ∈ ax d E.1)
    (hv : v ∈ ax d F.1) : coord ρ x F ≤ coord ρ x E + 2 * ρ + dq d n L ρ u v := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h := hS.dq_hyp hC
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply hS.le_coord hC.toConst
  intro w hw
  have he : dq d n L ρ w u ≤ 2 * ρ :=
    (dq_le_dc H hρ _ _).trans (df_le_cone H hρ E.2 hw hu)
  linarith [hS.coord_le hC (E := F) x hv, h.tri x w u, h.tri x u v]

theorem coord_pair (x y : Γ) (E : AxisId d n L) :
    dq d n L ρ x y ≤ coord ρ x E + 2 * ρ + coord ρ y E := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h := hS.dq_hyp hC
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply hS.le_coord hC.toConst
  intro u hu
  rw [sub_le_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply hS.le_coord hC.toConst
  intro v hv
  have he : dq d n L ρ u v ≤ 2 * ρ :=
    (dq_le_dc H hρ _ _).trans (df_le_cone H hρ E.2 hu hv)
  linarith [h.tri x u v, h.tri x v y, h.symm v y]

theorem cut_cost {x y : Γ} {E : AxisId d n L} {a b : Γ} (ha : a ∈ ax d E.1)
    (hb : b ∈ ax d E.1) (ht : 11 * ρ ≤ tw d x y a b) :
    ∃ u ∈ ax d E.1, ∃ v ∈ ax d E.1,
      dc d n L ρ x u + 2 * ρ + dc d n L ρ v y ≤ dc d n L ρ x y + 1 := by
  obtain ⟨c, hc, h⟩ := exists_lt_of_csInf_lt (s := {c | Chain d ρ {E | IsClass d n L E} x y c})
    ⟨_, .single x y⟩ (show sInf _ < dc d n L ρ x y + 1 by unfold dc df; linarith)
  obtain ⟨u, hu, v, hv, he⟩ := hS.cut hC.toConst
    (by linarith [hC.ρ_ge, hC.L_ge, hC.Δ_ge]) E.2 ha hb ht hc
  exact ⟨u, hu, v, hv, he.trans h.le⟩

theorem earlier_rel {x : Γ} {E F : AxisId d n L} {k l : Γ} (hk : k ∈ rel d n L)
    (hl : l ∈ rel d n L) (h : Earlier ρ x (cj hS.lhyp k E) (cj hS.lhyp l F)) : Earlier ρ x E F := by
  obtain ⟨u, hu, v, hv, ht⟩ := h
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  refine ⟨k⁻¹ * u, (mem_ax_cj H).1 hu, l⁻¹ * v, (mem_ax_cj H).1 hv, ?_⟩
  rw [dq_rel_left H hρ (inv_mem hk), dq_rel_right H hρ (inv_mem hl)]
  rwa [hS.coord_rel hC hk, hS.coord_rel hC hl] at ht

theorem earlier_gap {x : Γ} {E F : AxisId d n L} (h : Earlier ρ x E F) :
    coord ρ x E + ρ ≤ coord ρ x F := by
  obtain ⟨u, -, v, -, h⟩ := h
  linarith [hC.rho_ge, (hS.dq_hyp hC).nonneg u v]

theorem earlier_or {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (hE : Crossed hS.lhyp ρ x y E) (hF : Crossed hS.lhyp ρ x y F) :
    (∃ k ∈ rel d n L, cj hS.lhyp k E = F) ∨ Earlier ρ x E F ∨ Earlier ρ x F E := by
  obtain ⟨k, hk, a, ha, b, hb, h1⟩ := hE
  obtain ⟨l, hl, c, hc, e, he, h2⟩ := hF
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  let A := cj H k E
  let B := cj H l F
  by_cases h : B.1 = A.1
  · left
    refine ⟨l⁻¹ * k, mul_mem (inv_mem hl) hk, ?_⟩
    rw [← cj_cj, ← show cj H l F = cj H k E from Subtype.ext h, cj_cj, inv_mul_cancel, cj_one]
  right
  obtain ⟨u, hu, v, hv, h3⟩ := hS.cut_cost hC (E := A) ha hb (x := x) (y := y) (by linarith)
  have h4 := hS.tw_le_of_ne hC.toConst B.2 A.2 h hc he hu hv
  rw [tw_add x u, tw_add u v] at h2
  have Q := hS.dq_hyp hC
  have bd := dq_le_dc (n := n) (L := L) H hρ
  by_cases h5 : 11 * ρ ≤ tw d x u c e
  · right
    obtain ⟨s, hs, t, ht, h6⟩ := hS.cut_cost hC (E := B) hc he h5
    apply hS.earlier_rel hC hl hk
    refine ⟨t, ht, u, hu, ?_⟩
    have hy := (hS.coord_le hC (E := A) y hv).trans (bd y v)
    rw [dc_symm H hρ y v] at hy
    linarith only [h3, h6, hy, (hS.coord_le hC (E := B) x hs).trans (bd x s),
      bd t u, hS.coord_pair hC x y A, hmin]
  · left
    have h5' : 11 * ρ ≤ tw d v y c e := by linarith [hC.ρ_ge, hC.Δ_ge, hC.L_ge]
    obtain ⟨s, hs, t, ht, h6⟩ := hS.cut_cost hC (E := B) hc he h5'
    apply hS.earlier_rel hC hk hl
    refine ⟨v, hv, s, hs, ?_⟩
    have hy := (hS.coord_le hC (E := B) y ht).trans (bd y t)
    rw [dc_symm H hρ y t] at hy
    linarith only [h3, h6, hy, (hS.coord_le hC (E := A) x hu).trans (bd x u),
      bd v s, hS.coord_pair hC x y B, hmin]

theorem same_coord {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (hE : Crossed hS.lhyp ρ x y E) (hF : Crossed hS.lhyp ρ x y F)
    (h : |coord ρ x E - coord ρ x F| < ρ) : ∃ k ∈ rel d n L, cj hS.lhyp k E = F := by
  rw [abs_lt] at h
  rcases hS.earlier_or hC hmin hE hF with e | a | a
  · exact e
  · linarith [hS.earlier_gap hC a]
  · linarith [hS.earlier_gap hC a]

theorem ordered {x y : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (hE : Crossed hS.lhyp ρ x y E) (hF : Crossed hS.lhyp ρ x y F)
    (h : coord ρ x E < coord ρ x F) : Earlier ρ x E F := by
  rcases hS.earlier_or hC hmin hE hF with ⟨k, hk, rfl⟩ | a | a
  · rw [hS.coord_rel hC hk] at h; exact absurd h (lt_irrefl _)
  · exact a
  · linarith [hS.earlier_gap hC a, hC.rho_ge]

theorem coord_move (x g : Γ) (E : AxisId d n L) :
    |coord ρ x (cj hS.lhyp g E) - coord ρ x E| ≤ dq d n L ρ x (g * x) := by
  have h1 := hS.coord_tri hC x (g * x) (cj hS.lhyp g E)
  have h2 := hS.coord_tri hC (g * x) x (cj hS.lhyp g E)
  rw [hS.coord_mul hC] at h1 h2
  rw [(hS.dq_hyp hC).symm] at h2
  rw [abs_le]; constructor <;> linarith

theorem ordered_shift {x g : Γ} {E F : AxisId d n L} (h : Earlier ρ x E F)
    (h' : Earlier ρ x (cj hS.lhyp g E) (cj hS.lhyp g F)) :
    |(coord ρ x (cj hS.lhyp g E) - coord ρ x E) -
      (coord ρ x (cj hS.lhyp g F) - coord ρ x F)| ≤ 3 := by
  obtain ⟨u, hu, v, hv, h1⟩ := h
  obtain ⟨s, hs, t, ht, h2⟩ := h'
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have h3 := hS.coord_upper hC (E := cj H g E) (F := cj H g F) x
    ((mem_ax_conjS H).2 hu) ((mem_ax_conjS H).2 hv)
  have h4 := hS.coord_upper hC (E := E) (F := F) x ((mem_ax_cj H).1 hs) ((mem_ax_cj H).1 ht)
  rw [dq_mul H hρ] at h3 h4
  rw [abs_le]; constructor <;> linarith

theorem parallel_shift {x y g : Γ} (hmin : dc d n L ρ x y ≤ dq d n L ρ x y + 1)
    {E F : AxisId d n L} (hE : Crossed hS.lhyp ρ x y E) (hF : Crossed hS.lhyp ρ x y F)
    (hgE : Crossed hS.lhyp ρ x y (cj hS.lhyp g E))
    (hgF : Crossed hS.lhyp ρ x y (cj hS.lhyp g F))
    (h : 2 * dq d n L ρ x (g * x) < |coord ρ x E - coord ρ x F|) :
    |(coord ρ x (cj hS.lhyp g E) - coord ρ x E) -
      (coord ρ x (cj hS.lhyp g F) - coord ρ x F)| ≤ 3 := by
  have a := hS.coord_move hC x g E
  have b := hS.coord_move hC x g F
  have c := (hS.dq_hyp hC).nonneg x (g * x)
  rw [abs_le] at a b
  rcases lt_or_ge (coord ρ x E) (coord ρ x F) with he | he
  · rw [abs_of_neg (by linarith)] at h
    exact hS.ordered_shift hC (hS.ordered hC hmin hE hF he)
      (hS.ordered hC hmin hgE hgF (by linarith))
  · rw [abs_of_nonneg (by linarith)] at h
    rw [abs_sub_comm]
    exact hS.ordered_shift hC (hS.ordered hC hmin hF hE (by linarith))
      (hS.ordered hC hmin hgF hgE (by linarith))

end Stage

end MathlibExt.GroupTheory.BoundedBurnside
