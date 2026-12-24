/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.ProjIcc

/-!
# The upper boundary as a graph

The abscissas of the three arcs are strictly monotone. Invert each abscissa on its range
and glue the resulting functions, first at the corner contact and then at the top.
-/

open Real Set

namespace MovingSofa.Romik.Parameters

variable (p : Parameters)

/-- A continuous height function whose graph contains all three arcs of the first quadrant. -/
public structure Profile (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  corner : ∀ t ∈ Icc p.β (π / 4), h (p.P t) = p.Q t
  inner : ∀ t ∈ Icc p.β (π / 2), h (p.U t) = p.V t
  outer : ∀ t ∈ Icc p.β (π / 2), h (p.X t) = p.Y t

private lemma increasing {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t ∈ Ioo p.β (π / 2), t ≠ p.b → 0 < deriv f t) :
    StrictMonoOn f (Icc p.β (π / 2)) := by
  have h₁ : p.β ≤ p.b := by unfold b; linarith [p.β_lt]
  have h₂ : p.b ≤ π / 2 := by unfold b; linarith [p.β_pos]
  rw [← Icc_union_Icc_eq_Icc h₁ h₂]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc h₁) (isLeast_Icc h₂) <;>
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn <;>
    rw [interior_Icc] <;> intro t ht
  · exact hd t ⟨ht.1, ht.2.trans_le h₂⟩ ht.2.ne
  · exact hd t ⟨h₁.trans_lt ht.1, ht.2⟩ ht.1.ne'

/-- Moving from the first transition to the top, the outer abscissa decreases while
the inner abscissa and both heights increase. -/
public lemma contact_order : StrictAntiOn p.X (Icc p.β (π / 2)) ∧
    StrictMonoOn p.U (Icc p.β (π / 2)) ∧ StrictMonoOn p.Y (Icc p.β (π / 2)) ∧
    StrictMonoOn p.V (Icc p.β (π / 2)) := by
  obtain ⟨cx, cy⟩ := p.continuous_outer
  have pos (t : ℝ) (ht : t ∈ Ioo p.β (π / 2)) : 0 < sin t ∧ 0 < cos t := by
    have h := p.β_pos.trans ht.1
    exact ⟨sin_pos_of_pos_of_lt_pi h (by linarith [ht.2, pi_pos]),
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht.2⟩⟩
  have hn : StrictMonoOn (fun t ↦ -p.X t) (Icc p.β (π / 2)) := by
    apply p.increasing cx.neg
    intro t ht hb
    obtain ⟨k, hk, hx, _⟩ := p.speeds ht.1 hb
    change 0 < deriv (-p.X) t
    rw [hx.neg.deriv, neg_mul, neg_neg]
    exact mul_pos hk.1 (pos t ht).1
  refine ⟨by simpa using hn.neg, p.increasing (cx.sub continuous_cos) ?_,
    p.increasing cy ?_, p.increasing (continuous_sin.sub cy) ?_⟩
  · intro t ht hb
    obtain ⟨k, hk, _, _, hu, _⟩ := p.speeds ht.1 hb
    rw [hu.deriv]
    exact mul_pos (sub_pos.mpr hk.2) (pos t ht).1
  · intro t ht hb
    obtain ⟨k, hk, _, hy, _⟩ := p.speeds ht.1 hb
    rw [hy.deriv]
    exact mul_pos hk.1 (pos t ht).2
  · intro t ht hb
    obtain ⟨k, hk, _, _, _, hv⟩ := p.speeds ht.1 hb
    rw [hv.deriv]
    exact mul_pos (sub_pos.mpr hk.2) (pos t ht).2

private lemma corner_sign {t : ℝ} (ht : t ∈ Ioo p.β (π / 4)) :
    deriv p.P t < 0 ∧ deriv p.Q t < 0 := by
  have h₁ : t < π / 2 - t := by linarith [ht.2]
  have h₂ : π / 2 - t < p.b := by unfold b; linarith [ht.1]
  have h₃ := ht.1.trans h₁
  have h₄ := h₁.trans h₂
  have h₅ := h₃.trans h₂
  have hmn := p.M_bounds.1 ⟨ht.1.le, h₄.le⟩ ⟨h₃.le, h₂.le⟩ h₁
  have hn := p.M_bounds.1 ⟨h₃.le, h₂.le⟩ (right_mem_Icc.mpr h₅.le) h₂
  rw [(p.reflect t).1] at hmn hn
  rw [p.M_bounds.2] at hn
  have h := p.β_pos.trans ht.1
  have hs := sin_pos_of_pos_of_lt_pi h (by linarith [ht.2, pi_pos])
  have hsc : sin t < cos t := by
    rw [← cos_pi_div_two_sub]
    exact strictAntiOn_cos ⟨h.le, by linarith [ht.2, pi_pos]⟩
      ⟨h.le.trans h₁.le, by linarith [pi_pos]⟩ h₁
  have hd : 1 - 3 * p.N t / 2 < 0 := by linarith
  have he : 1 - 3 * p.M t / 2 < 1 - 3 * p.N t / 2 := by linarith
  rw [(p.corner_deriv t).1.deriv, (p.corner_deriv t).2.deriv]
  exact ⟨add_neg (mul_neg_of_neg_of_pos hd (hs.trans hsc))
    (mul_neg_of_neg_of_pos (he.trans hd) hs), sub_neg.mpr
    ((mul_lt_mul_of_pos_right he (hs.trans hsc)).trans (mul_lt_mul_of_neg_left hsc hd))⟩

private lemma corner_order : StrictAntiOn p.P (Icc p.β (π / 4)) ∧
    StrictAntiOn p.Q (Icc p.β (π / 4)) := by
  constructor <;> apply strictAntiOn_of_deriv_neg (convex_Icc _ _) <;>
    first | (unfold P N M; fun_prop) | (unfold Q N M; fun_prop) | rw [interior_Icc]
  · exact fun _ ht ↦ (p.corner_sign ht).1
  · exact fun _ ht ↦ (p.corner_sign ht).2

/-- The horizontal ranges of the three arcs partition the half-width at their common ends. -/
public lemma ranges : p.P '' Icc p.β (π / 4) = Icc 0 (p.U p.β) ∧
    p.U '' Icc p.β (π / 2) = Icc (p.U p.β) (p.a / 2) ∧
    p.X '' Icc p.β (π / 2) = Icc (p.a / 2) p.a := by
  have h : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  have cp : Continuous p.P := by unfold P M N; fun_prop
  have cu : Continuous p.U := p.continuous_outer.1.sub continuous_cos
  rw [cp.continuousOn.image_Icc_of_antitoneOn p.β_lt.le p.corner_order.1.antitoneOn,
    cu.continuousOn.image_Icc_of_monotoneOn h p.contact_order.2.1.monotoneOn,
    p.continuous_outer.1.continuousOn.image_Icc_of_antitoneOn h p.contact_order.1.antitoneOn,
    p.center.1, p.join.2.2.1, p.top.2.2.1, p.top.1, p.join.1]
  exact ⟨rfl, rfl, rfl⟩

private lemma invert {x y : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (cx : Continuous x) (cy : Continuous y) (hi : InjOn x (Icc a b))
    (hr : x '' Icc a b = Icc c d) : ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t ∈ Icc a b, h (x t) = y t := by
  have hj : BijOn x (Icc a b) (Icc c d) := by
    rw [← hr]
    exact ⟨mapsTo_image _ _, hi, Subset.rfl⟩
  have hcd := (hj.mapsTo (left_mem_Icc.mpr hab)).1.trans (hj.mapsTo (left_mem_Icc.mpr hab)).2
  have ce : Continuous (hj.equiv x) :=
    (cx.comp continuous_subtype_val).subtype_mk (fun t ↦ hj.mapsTo t.property)
  let e := ce.homeoOfEquivCompactToT2
  let g (z : Icc c d) := y (e.symm z)
  refine ⟨IccExtend hcd g, continuous_IccExtend_iff.mpr
    (cy.comp (continuous_subtype_val.comp e.symm.continuous)), ?_⟩
  intro t ht
  rw [IccExtend_of_mem hcd g (hj.mapsTo ht)]
  change y (e.symm (e ⟨t, ht⟩)) = y t
  rw [e.symm_apply_apply]

/-- One continuous function parametrizes all three arcs as graphs over the horizontal axis. -/
public lemma exists_profile : ∃ h, p.Profile h := by
  have hb : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  obtain ⟨cx, cy⟩ := p.continuous_outer
  obtain ⟨f, cf, hf⟩ := invert p.β_lt.le (by unfold P M N; fun_prop : Continuous p.P)
    (by unfold Q M N; fun_prop : Continuous p.Q) p.corner_order.1.injOn p.ranges.1
  obtain ⟨g, cg, hg⟩ := invert hb (x := p.U) (y := p.V) (cx.sub continuous_cos)
    (continuous_sin.sub cy) p.contact_order.2.1.injOn p.ranges.2.1
  obtain ⟨k, ck, hk⟩ := invert hb cx cy p.contact_order.1.injOn p.ranges.2.2
  have hfg := hf _ (left_mem_Icc.mpr p.β_lt.le)
  rw [p.join.2.2.1, p.join.2.2.2, ← hg _ (left_mem_Icc.mpr hb)] at hfg
  have hgk := hg _ (right_mem_Icc.mpr hb)
  have hk' := hk _ (right_mem_Icc.mpr hb)
  rw [p.top.2.2.1, p.top.2.2.2] at hgk
  rw [p.top.1, p.top.2.1] at hk'
  have hu (t) (ht : t ∈ Icc p.β (π / 2)) : p.U t ∈ Icc (p.U p.β) (p.a / 2) :=
    p.ranges.2.1 ▸ mem_image_of_mem _ ht
  have hle := (hu _ (left_mem_Icc.mpr hb)).2
  let l (x : ℝ) := if x ≤ p.a / 2 then g x else k x
  have cl : Continuous l := cg.if_le ck continuous_id continuous_const
    (fun _ e ↦ e.symm ▸ hgk.trans hk'.symm)
  have hl : l (p.U p.β) = g (p.U p.β) := ite_eq_left hle
  refine ⟨fun x ↦ if x ≤ p.U p.β then f x else l x, cf.if_le cl continuous_id
    continuous_const (fun _ e ↦ e.symm ▸ hfg.trans hl.symm), ?_, ?_, ?_⟩
  · intro t ht
    have h : p.P t ∈ Icc 0 (p.U p.β) := p.ranges.1 ▸ mem_image_of_mem _ ht
    rw [ite_eq_left h.2, hf t ht]
  · intro t ht
    rcases (hu t ht).1.eq_or_lt with h | h
    · rw [← h, ite_eq_left le_rfl, hfg, h, hg t ht]
    · rw [ite_eq_right (not_le.mpr h)]
      exact (ite_eq_left (hu t ht).2).trans (hg t ht)
  · intro t ht
    have h : p.X t ∈ Icc (p.a / 2) p.a := p.ranges.2.2 ▸ mem_image_of_mem _ ht
    have e : l (p.X t) = k (p.X t) := by
      rcases h.1.eq_or_lt with e | e
      · rw [← e, show l (p.a / 2) = g (p.a / 2) from ite_eq_left le_rfl, hgk, hk']
      · exact ite_eq_right (not_le.mpr e)
    rw [← hk t ht, ← e]
    split
    · rename_i hx
      rw [le_antisymm hx (hle.trans h.1), hfg, hl]
    · rfl

/-- Each point of the first-quadrant profile comes from one of the three arcs. -/
public lemma cover {x : ℝ} (hx : x ∈ Icc 0 p.a) :
    x ∈ p.P '' Icc p.β (π / 4) ∨ x ∈ p.U '' Icc p.β (π / 2) ∨ x ∈ p.X '' Icc p.β (π / 2) := by
  rw [p.ranges.1, p.ranges.2.1, p.ranges.2.2]
  rcases le_total x (p.U p.β) with h | h
  · exact .inl ⟨hx.1, h⟩
  rcases le_total x (p.a / 2) with k | k
  · exact .inr (.inl ⟨h, k⟩)
  · exact .inr (.inr ⟨k, hx.2⟩)

/-- Every profile height between the axis and the tip lies between zero and one half. -/
public lemma height {h : ℝ → ℝ} (hh : p.Profile h) {x : ℝ} (hx : x ∈ Icc 0 p.a) :
    h x ∈ Icc (0 : ℝ) (1 / 2) := by
  have hb : p.β ≤ π / 2 := by linarith [p.β_lt, pi_pos]
  obtain ⟨_, _, hy, hv⟩ := p.contact_order
  have hv₀ : 0 ≤ p.V p.β := by
    rw [V, p.join.2.1, sub_zero]
    exact sin_nonneg_of_nonneg_of_le_pi p.β_pos.le (by linarith [pi_pos])
  rcases p.cover hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [hh.corner _ ht]
    have hq := p.corner_order.2.antitoneOn
    refine ⟨p.center.2.trans (hq ht (right_mem_Icc.mpr p.β_lt.le) ht.2), ?_⟩
    apply (hq (left_mem_Icc.mpr p.β_lt.le) ht ht.1).trans
    rw [p.join.2.2.2, ← p.top.2.2.2]
    exact hv.monotoneOn (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  · rw [hh.inner _ ht, ← p.top.2.2.2]
    exact ⟨hv₀.trans (hv.monotoneOn (left_mem_Icc.mpr hb) ht ht.1),
      hv.monotoneOn ht (right_mem_Icc.mpr hb) ht.2⟩
  · rw [hh.outer _ ht, ← p.top.2.1, ← p.join.2.1]
    exact ⟨hy.monotoneOn (left_mem_Icc.mpr hb) ht ht.1,
      hy.monotoneOn ht (right_mem_Icc.mpr hb) ht.2⟩

end MovingSofa.Romik.Parameters
