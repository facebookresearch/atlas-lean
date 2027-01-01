/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Encoding
import Mathlib.Tactic.Linarith

/-!
# Labels and mates for the small points of a board
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open Boundary

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

local notation "V" => ℝ × ℝ

private theorem triple_large (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    {a c e : Pin d s} (hac : a ≠ c) (hce : c ≠ e) (hea : e ≠ a) (u v w : Bool) :
    (budget d : ℝ) < |turn (a.vertex u) (c.vertex v) (e.vertex w)| := by
  have hn := GapEstimates.scale_ge h.large
  have ht := he.triple _ _ _ (a.small h he.coarseBound) (c.small h he.coarseBound)
    (e.small h he.coarseBound)
    ((tag_inj h he).ne hac) ((tag_inj h he).ne hce) ((tag_inj h he).ne hea) u v w
  have hh := ((budget_bounds h).2.trans_le
    (pow_le_pow_right₀ (by omega) (show 799 ≤ 999 by decide))).trans_le ht
  rw [Pin.vertex, Pin.vertex, Pin.vertex, turn_pt]
  exact_mod_cast hh

private theorem repeated (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    {a e : Pin d s} {u v w : Bool} (huv : a.vertex u ≠ a.vertex v)
    (huw : a.vertex u ≠ e.vertex w) (hvw : a.vertex v ≠ e.vertex w) :
    turn (a.vertex u) (a.vertex v) (e.vertex w) ≠ 0 := by
  have hv : v = !u := Bool.eq_not_of_ne fun h' => huv (by rw [h'])
  subst v
  apply pair_ne h he
  rintro rfl
  have hw : w = !u := Bool.eq_not_of_ne fun h' => huw (by rw [h'])
  exact hvw (by rw [hw])

private theorem general (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    General (Anchors.B :: (anchors h he).A :: ordinary d) := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a, u, rfl⟩ := (mem_small h).mp hx
  obtain ⟨c, v, rfl⟩ := (mem_small h).mp hy
  obtain ⟨e, w, rfl⟩ := (mem_small h).mp hz
  by_cases hac : a = c
  · subst c
    exact repeated h he hxy hxz hyz
  by_cases hce : c = e
  · subst e
    rw [turn_cycle]
    exact repeated h he hyz hxy.symm hxz.symm
  by_cases hea : e = a
  · subst e
    rw [← turn_cycle]
    exact repeated h he hxz.symm hyz.symm hxy
  have ht : 0 ≤ (budget d : ℝ) := by exact_mod_cast (budget_bounds h).1
  exact abs_pos.mp (ht.trans_lt (triple_large h he hac hce hea _ _ _))

private theorem paired (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (mate : (V) → V) (hm : ∀ (a : Pin d s) (u : Bool), mate (a.vertex u) = a.vertex (!u)) :
    Paired mate (budget d : ℝ) (Anchors.B :: (anchors h he).A :: ordinary d) := by
  have aux (a : Pin d s) (u v : Bool) (z : V) (ht : turn (a.vertex u) (a.vertex v) z < 0) :
      Mates mate (a.vertex u) (a.vertex v) := by
    have hn : u ≠ v := by
      rintro rfl
      rw [← turn_cycle] at ht
      linarith only [ht, turn_swap z (a.vertex u) (a.vertex u)]
    exact ⟨(hm a u).trans (congrArg _ (Bool.not_eq_iff.mpr hn)),
      (hm a v).trans (congrArg _ (Bool.not_eq_iff.mpr hn.symm))⟩
  intro x hx y hy z hz ht hu
  obtain ⟨a, u, rfl⟩ := (mem_small h).mp hx
  obtain ⟨c, v, rfl⟩ := (mem_small h).mp hy
  obtain ⟨e, w, rfl⟩ := (mem_small h).mp hz
  by_cases hac : a = c
  · subst c
    exact Or.inl (aux _ _ _ _ ht)
  by_cases hce : c = e
  · subst e
    rw [turn_cycle] at ht
    exact Or.inr (Or.inl (aux _ _ _ _ ht))
  by_cases hea : e = a
  · subst e
    rw [← turn_cycle] at ht
    exact Or.inr (Or.inr (aux _ _ _ _ ht))
  have hh := triple_large h he hac hce hea u v w
  rw [abs_of_neg ht] at hh
  exact (hh.not_ge hu).elim

/-- For a finite board with the scale estimates, the small points are in
general position and have charges with a lower bound of twice the fee per change of site,
with the prescribed budget and adjacency. The base endpoints are mates
and the upper endpoint has the root label. -/
theorem labelled [Fintype ι] (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    let g := anchors h he
    ∃ (lab : (V) → ι) (mate : (V) → V), lab g.A = r ∧
      Charges adj lab mate (Anchors.B :: g.A :: ordinary d) (2 * (fee d : ℝ)) (budget d : ℝ) ∧
      General (Anchors.B :: g.A :: ordinary d) ∧ Mates mate g.A Anchors.B := by
  obtain ⟨p, hp⟩ := has_port d.bound (s r)
  let rootPin : Pin d s := ⟨r, p, hp⟩
  let : Nonempty (Pin d s) := ⟨rootPin⟩
  let read := Function.invFun (fun z : Pin d s × Bool => z.1.vertex z.2)
  have hr (a : Pin d s) (u : Bool) : read (a.vertex u) = (a, u) :=
    Function.leftInverse_invFun (vertex_inj h he) (a, u)
  let lab := fun x => (read x).1.site
  let mate := fun x => (read x).1.vertex (!(read x).2)
  have hl (a : Pin d s) (u : Bool) : lab (a.vertex u) = a.site := by simp only [lab, hr]
  have hm (a : Pin d s) (u : Bool) : mate (a.vertex u) = a.vertex (!u) := by simp only [mate, hr]
  have hb : rootPin.vertex false = Anchors.B := (base_ends h (a := rootPin) rfl).1
  have ha : rootPin.vertex true = (anchors h he).A := (base_ends h (a := rootPin) rfl).2
  refine ⟨lab, mate, ?_, ?_, general h he, ?_⟩
  · rw [← ha, hl]
  · refine ⟨?_, budget_gap h, paired h he mate hm, ?_, ?_, ?_⟩
    · exact mul_pos (by norm_num) (by exact_mod_cast fee_pos h)
    · intro x hx
      obtain ⟨a, u, rfl⟩ := (mem_small h).mp hx
      rw [hm, hl, hl]
    · intro j
      obtain ⟨q, hq⟩ := has_port d.bound (s j)
      let a : Pin d s := ⟨j, q, hq⟩
      exact ⟨a.vertex false, (mem_small h).mpr ⟨a, false, rfl⟩, hl a false⟩
    · intro x hx y hy
      obtain ⟨a, u, rfl⟩ := (mem_small h).mp hx
      obtain ⟨c, v, rfl⟩ := (mem_small h).mp hy
      rw [hm, hm, hl, hl]
      exact fun hs => change h he hs u v
  · rw [← ha, ← hb]
    exact ⟨hm rootPin true, hm rootPin false⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
