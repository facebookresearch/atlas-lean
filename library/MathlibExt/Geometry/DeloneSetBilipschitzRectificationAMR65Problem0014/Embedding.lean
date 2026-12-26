/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polygonal routing through a chain of balls

Cut a simple polygonal arc at its last visit to the ball of the first endpoint and at the
next visit to the ball of the second. Join each endpoint to the corresponding cut by a
radius. Intersections of two such radii based at a common endpoint force equal boundary gates.
-/

open Set Metric

namespace MathlibExt.Geometry.PlanarRouting

private structure Arc (s : Set ℂ) (a b : ℝ) (f : ℝ → ℂ) : Prop where
  le : a ≤ b
  cont : ContinuousOn f (Icc a b)
  inj : InjOn f (Icc a b)
  mem : MapsTo f (Icc a b) s
  pieces : ∃ w : Set (ℂ × ℂ), w.Finite ∧ ∀ t ∈ Icc a b, ∃ p ∈ w, f t = p.1 * t + p.2

private def Join (s : Set ℂ) (x y : ℂ) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → ℂ), Arc s a b f ∧ f a = x ∧ f b = y

variable {s : Set ℂ} {x y z : ℂ} {a b c d : ℝ} {f g : ℝ → ℂ}

private theorem straight (h : segment ℝ x y ⊆ s) : Join s x y := by
  by_cases he : x = y
  · subst y
    refine ⟨0, 0, fun _ ↦ x, ⟨le_rfl, continuousOn_const, ?_, fun _ _ ↦ h (left_mem_segment ..),
      {(0, x)}, finite_singleton _, fun t _ ↦ ⟨_, rfl, by simp⟩⟩, rfl, rfl⟩
    simp
  refine ⟨0, 1, AffineMap.lineMap x y, ⟨zero_le_one,
    (lipschitzWith_lineMap _ _).continuous.continuousOn,
    (AffineMap.lineMap_injective ℝ he).injOn, fun _ ht ↦ h (lineMap_mem_segment ℝ x y ht),
    {(y - x, x)}, finite_singleton _, fun t _ ↦ ⟨_, rfl, ?_⟩⟩, by simp, by simp⟩
  simp only [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

private theorem Arc.restrict (h : Arc s a b f) (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d) :
    Arc s c d f := by
  have sub := Icc_subset_Icc hc hd
  obtain ⟨w, hw, he⟩ := h.pieces
  exact ⟨hcd, h.cont.mono sub, h.inj.mono sub, fun _ ht ↦ h.mem (sub ht),
    w, hw, fun t ht ↦ he t (sub ht)⟩

private theorem Arc.append (hf : Arc s a b f) (hg : Arc s c d g) (h : f b = g c)
    (hdis : ∀ t ∈ Icc a b, ∀ u ∈ Icc c d, f t = g u → t = b) : Join s (f a) (g d) := by
  let l := d - c + b
  let r (t : ℝ) := t - b + c
  let p (t : ℝ) := if t ≤ b then f t else g (r t)
  have hbl : b ≤ l := by unfold l; linarith [hg.le]
  have hr : MapsTo r (Icc b l) (Icc c d) := by
    intro t ht
    unfold r
    have ht₂ : t ≤ d - c + b := ht.2
    constructor <;> linarith [ht.1]
  have hl : EqOn p f (Icc a b) := fun _ ht ↦ ite_eq_left ht.2
  have hright : EqOn p (g ∘ r) (Icc b l) := by
    intro t ht
    by_cases hb : t ≤ b
    · have he := le_antisymm hb ht.1
      subst t
      simp [p, r, h]
    · exact ite_eq_right hb
  have hun : Icc a l = Icc a b ∪ Icc b l := (Icc_union_Icc_eq_Icc hf.le hbl).symm
  have hcross (t) (ht : t ∈ Icc a b) (u) (hu : u ∈ Icc b l) (he : p t = p u) : t = u := by
    rw [hl ht, hright hu, Function.comp_apply] at he
    have ht' := hdis t ht _ (hr hu) he
    rw [ht', h] at he
    have hu' : c = u - b + c := hg.inj (left_mem_Icc.mpr hg.le) (hr hu) he
    linarith
  refine ⟨a, l, p, ⟨hf.le.trans hbl, ?_, ?_, ?_, ?_⟩, hl (left_mem_Icc.mpr hf.le), ?_⟩
  · rw [hun]
    have hrc : Continuous r := (continuous_id.sub continuous_const).add continuous_const
    exact (hf.cont.congr hl).union_of_isClosed
      ((hg.cont.comp hrc.continuousOn hr).congr hright) isClosed_Icc isClosed_Icc
  · rw [hun]
    rintro t (ht | ht) u (hu | hu) he
    · exact hf.inj ht hu ((hl ht).symm.trans (he.trans (hl hu)))
    · exact hcross t ht u hu he
    · exact (hcross u hu t ht he.symm).symm
    · have eq : r t = r u := hg.inj (hr ht) (hr hu) ((hright ht).symm.trans (he.trans (hright hu)))
      unfold r at eq; linarith
  · rw [hun]
    rintro t (ht | ht)
    · rw [hl ht]; exact hf.mem ht
    · rw [hright ht]; exact hg.mem (hr ht)
  · obtain ⟨v, hv, hv'⟩ := hf.pieces
    obtain ⟨w, hw, hw'⟩ := hg.pieces
    let T (q : ℂ × ℂ) := (q.1, q.2 + q.1 * ((c : ℂ) - b))
    refine ⟨v ∪ T '' w, hv.union (hw.image _), fun t ht ↦ ?_⟩
    rw [hun] at ht
    rcases ht with ht | ht
    · obtain ⟨q, hq, eq⟩ := hv' t ht
      exact ⟨q, Or.inl hq, (hl ht).trans eq⟩
    · obtain ⟨q, hq, eq⟩ := hw' _ (hr ht)
      refine ⟨T q, Or.inr (mem_image_of_mem _ hq), ?_⟩
      rw [hright ht, Function.comp_apply, eq]
      simp only [r, T, Complex.ofReal_add, Complex.ofReal_sub]
      ring
  · rw [hright (right_mem_Icc.mpr hbl), Function.comp_apply]
    congr 1
    unfold r l; ring

private theorem Join.trans (hx : Join s x y) (hy : Join s y z) : Join s x z := by
  obtain ⟨a, b, f, hf, rfl, rfl⟩ := hx
  obtain ⟨c, d, g, hg, he, rfl⟩ := hy
  have K := isCompact_Icc.image_of_continuousOn hg.cont
  have hc := hf.cont.preimage_isClosed_of_isClosed isClosed_Icc K.isClosed
  obtain ⟨t, ⟨ht, u, hu, eq⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isLeast
      ⟨b, right_mem_Icc.mpr hf.le, c, left_mem_Icc.mpr hg.le, he⟩
  refine (hf.restrict le_rfl ht.2 ht.1).append (hg.restrict hu.1 le_rfl hu.2) eq.symm ?_
  intro t' ht' u' hu' h'
  exact le_antisymm ht'.2 (hmin ⟨⟨ht'.1, ht'.2.trans ht.2⟩, u', ⟨hu.1.trans hu'.1, hu'.2⟩, h'.symm⟩)

private theorem Join.normalize (h : Join s x y) (hne : x ≠ y) :
    ∃ f, Arc s 0 1 f ∧ f 0 = x ∧ f 1 = y := by
  obtain ⟨a, b, f, hf, rfl, rfl⟩ := h
  let r := (AffineMap.lineMap a b : ℝ → ℝ)
  have hr : MapsTo r (Icc 0 1) (Icc a b) := by
    intro t ht
    exact (convex_Icc a b).segment_subset (left_mem_Icc.mpr hf.le) (right_mem_Icc.mpr hf.le)
      (lineMap_mem_segment ℝ a b ht)
  refine ⟨f ∘ r, ⟨zero_le_one, hf.cont.comp (lipschitzWith_lineMap a b).continuous.continuousOn hr,
    hf.inj.comp (AffineMap.lineMap_injective ℝ (ne_of_apply_ne f hne)).injOn hr,
    hf.mem.comp hr, ?_⟩, by simp [r], by simp [r]⟩
  obtain ⟨w, hw, hw'⟩ := hf.pieces
  let T (q : ℂ × ℂ) := (q.1 * ((b : ℂ) - a), q.2 + q.1 * (a : ℂ))
  refine ⟨T '' w, hw.image _, fun t ht ↦ ?_⟩
  obtain ⟨q, hq, eq⟩ := hw' _ (hr ht)
  refine ⟨T q, mem_image_of_mem _ hq, ?_⟩
  rw [Function.comp_apply, eq]
  simp only [T, r, AffineMap.lineMap_apply_module, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem Join.cut (h : Join s x y) {R : ℝ} (hr : 0 < R) (hxy : R + R < dist x y) :
    Join {u | (u ∈ s ∧ R ≤ dist u x ∧ R ≤ dist u y) ∨
      ∃ o ∈ ({x, y} : Set ℂ), ∃ v ∈ s, dist v o = R ∧ u ∈ segment ℝ o v} x y := by
  obtain ⟨a, b, f, hf, rfl, rfl⟩ := h
  have hd : R ≤ dist (f a) (f b) := by linarith
  have h₀ : ContinuousOn (fun t ↦ dist (f t) (f a)) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn hf.cont
  have h₁ : ContinuousOn (fun t ↦ dist (f t) (f b)) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn hf.cont
  have hne : R ∈ Icc (dist (f a) (f a)) (dist (f b) (f a)) := by
    rw [dist_self, dist_comm]; exact ⟨hr.le, hd⟩
  obtain ⟨t₀, ht₀, he₀⟩ := intermediate_value_Icc hf.le h₀ hne
  have K := h₀.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := R))
  obtain ⟨u, ⟨hu, eu⟩, hmax⟩ :=
    (isCompact_Icc.of_isClosed_subset K inter_subset_left).exists_isGreatest ⟨t₀, ht₀, he₀⟩
  change dist (f u) (f a) = R at eu
  have hu' : R ≤ dist (f u) (f b) := by
    linarith [dist_triangle_left (f a) (f b) (f u), dist_comm (f a) (f u), dist_comm (f b) (f u)]
  have sub := Icc_subset_Icc hu.1 (le_refl b)
  have hne' : R ∈ Icc (dist (f b) (f b)) (dist (f u) (f b)) := by
    rw [dist_self]; exact ⟨hr.le, hu'⟩
  obtain ⟨t₁, ht₁, he₁⟩ := intermediate_value_Icc' hu.2 (h₁.mono sub) hne'
  have K' := (h₁.mono sub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := R))
  obtain ⟨v, ⟨hv, ev⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset K' inter_subset_left).exists_isLeast ⟨t₁, ht₁, he₁⟩
  change dist (f v) (f b) = R at ev
  have middle (t : ℝ) (ht : t ∈ Icc u v) : R ≤ dist (f t) (f a) ∧ R ≤ dist (f t) (f b) := by
    have ht' : t ∈ Icc a b := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    constructor
    · by_contra! hn
      have hh : R ∈ Icc (dist (f t) (f a)) (dist (f b) (f a)) := ⟨hn.le, hne.2⟩
      obtain ⟨w, hw, he⟩ := intermediate_value_Icc ht'.2 (h₀.mono (Icc_subset_Icc ht'.1 le_rfl)) hh
      have hwu : w ≤ u := hmax ⟨⟨ht'.1.trans hw.1, hw.2⟩, he⟩
      exact hn.ne (by rw [le_antisymm (hw.1.trans hwu) ht.1, eu])
    · by_contra! hn
      have hh : R ∈ Icc (dist (f t) (f b)) (dist (f u) (f b)) := ⟨hn.le, hu'⟩
      obtain ⟨w, hw, he⟩ := intermediate_value_Icc' ht.1 (h₁.mono (Icc_subset_Icc hu.1 ht'.2)) hh
      have hvw : v ≤ w := hmin ⟨⟨hw.1, hw.2.trans ht'.2⟩, he⟩
      exact hn.ne (by rw [le_antisymm ht.2 (hvw.trans hw.2), ev])
  refine (straight ?_).trans (y := f u) (Join.trans (y := f v) ?_ (straight ?_))
  · exact fun _ ht ↦ Or.inr ⟨f a, by simp, f u, hf.mem hu, eu, ht⟩
  · have hm := hf.restrict hu.1 hv.2 hv.1
    exact ⟨u, v, f, ⟨hm.le, hm.cont, hm.inj, fun t ht ↦ Or.inl ⟨hm.mem ht, middle t ht⟩,
      hm.pieces⟩, rfl, rfl⟩
  · rw [segment_symm]
    exact fun _ ht ↦ Or.inr ⟨f b, by simp, f v, hf.mem (sub hv), ev, ht⟩

/-- Let $v_0,\ldots,v_n$ be samples in $\mathbb C$ with consecutive distances at most $L \ge 0$.
Suppose $R > 0$ and $2R < |v_0-v_n|$. There is a continuous injective parametrization on
$[0,1]$ from $v_0$ to $v_n$ whose value at each $t$ is $at+b$ for one of finitely many
pairs $(a,b) \in \mathbb C^2$. Each point of the arc either lies within distance $L$ of a
sample and at distance at least $R$ from both endpoints, or belongs to a closed segment from
an endpoint to a point exactly $R$ from that endpoint and within distance $L$ of a sample. -/
public theorem route {n : ℕ} {L R : ℝ} (v : ℕ → ℂ) (hl : 0 ≤ L) (hr : 0 < R)
    (hstep : ∀ j < n, dist (v j) (v (j + 1)) ≤ L) (hsep : R + R < dist (v 0) (v n)) :
    ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f 0 = v 0 ∧ f 1 = v n ∧
      (∃ w : Set (ℂ × ℂ), w.Finite ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ w, f t = p.1 * t + p.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ((∃ k ≤ n, dist (f t) (v k) ≤ L) ∧ R ≤ dist (f t) (v 0) ∧ R ≤ dist (f t) (v n)) ∨
        ∃ o ∈ ({v 0, v n} : Set ℂ), ∃ z : ℂ, (∃ k ≤ n, dist z (v k) ≤ L) ∧
          dist z o = R ∧ f t ∈ segment ℝ o z := by
  let S : Set ℂ := {u | ∃ k ≤ n, dist u (v k) ≤ L}
  have aux (j : ℕ) (hj : j ≤ n) : Join S (v 0) (v j) := by
    induction j with
    | zero =>
      apply straight
      simpa [S] using show v 0 ∈ S from ⟨0, hj, by simpa⟩
    | succ j ih =>
      refine (ih (by omega)).trans (straight (fun u hu ↦ ?_))
      exact ⟨j, by omega, (mem_closedBall.mp (segment_subset_closedBall_left _ _ hu)).trans
        (hstep j hj)⟩
  obtain ⟨f, hf, h₀, h₁⟩ := ((aux n le_rfl).cut hr hsep).normalize
    (dist_pos.mp (lt_trans (add_pos hr hr) hsep))
  exact ⟨f, hf.cont, hf.inj, h₀, h₁, hf.pieces, fun _ ht ↦ hf.mem ht⟩

end MathlibExt.Geometry.PlanarRouting
