/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNineDefs
import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP
import Mathlib.Order.FixedPoints
import Mathlib.Topology.UnitInterval
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import Mathlib.Tactic.Linarith

/-!
# NP membership for planar bipartite subcubic DOMINATING SET with girth at least nine

We supplement the bipartite subcubic verifier with a sweep order of the drawing and
exclude short cycles on the listed vertices. Only endpoints need to be listed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine

open DominatingSet DominatingSetGirthNineHX85K14Free
open MetaMathlibExt BitstringEncoding ComplexityTheory FiveColor
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyFromRaw)
open SimpleGraph

private abbrev Bar := ℕ × ℕ × ℕ
private def EndPt (e : Bar) (x : ℕ) := x = e.1 ∨ x = e.2.1
private def Inside (e : Bar) (x : ℕ) := e.1 < x ∧ x < e.2.1

private def Ordered (s : List Bar) : Prop :=
  (∀ e ∈ s, e.1 < e.2.1) ∧
  ∀ e ∈ s, ∀ f ∈ s, ∀ g ∈ s, ∀ x, EndPt f x → EndPt g x → Inside e x →
    (f.2.2 < e.2.2 ∧ g.2.2 < e.2.2) ∨ (e.2.2 < f.2.2 ∧ e.2.2 < g.2.2)

private def Below (s : List Bar) (x : ℕ) (e : Bar) : Prop :=
  e ∈ s ∧ Inside e x ∧ ∃ f ∈ s, EndPt f x ∧ e.2.2 < f.2.2

private def Above (s : List Bar) (x : ℕ) (e : Bar) : Prop :=
  e ∈ s ∧ Inside e x ∧ ∃ f ∈ s, EndPt f x ∧ f.2.2 < e.2.2

private theorem ranks {s : List Bar} (hs : Ordered s) {x : ℕ} {e f : Bar}
    (he : Below s x e) (hf : Above s x f) : e.2.2 < f.2.2 := by
  obtain ⟨a, ha, hax, h₁⟩ := he.2.2
  obtain ⟨b, hb, hbx, h₂⟩ := hf.2.2
  rcases hs.2 e he.1 a ha b hb x hax hbx he.2.1 with h | h
  · exact absurd h.1 (not_lt.mpr h₁.le)
  · exact h.2.trans h₂

private abbrev Y := ℕ → Set.Icc (0 : ℝ) 1

private noncomputable def line (y : Y) (e : Bar) (t : ℝ) : ℝ :=
  y e.1 + (t - e.1) * (((y e.2.1 : ℝ) - y e.1) / (e.2.1 - (e.1 : ℝ)))

private theorem atEnd {e : Bar} (he : e.1 < e.2.1) (y : Y) {x : ℕ} (hx : EndPt e x) :
    line y e x = y x := by
  rcases hx with rfl | rfl
  · simp [line]
  have h : (e.2.1 : ℝ) - e.1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast he)).ne'
  unfold line
  rw [mul_div_assoc', mul_comm, mul_div_cancel_right₀ _ h]
  ring

private theorem between {a b t u v : ℝ} (ht : a < t) (ht' : t < b)
    (ha : u + a * v ≤ 0) (hb : u + b * v ≤ 0) :
    u + t * v ≤ 0 ∧ (0 ≤ u + t * v → u + a * v = 0 ∧ u + b * v = 0) := by
  rcases lt_trichotomy v 0 with h | h | h
  · have := mul_lt_mul_of_neg_right ht h
    constructor
    · linarith
    · intro; exfalso; linarith
  · subst v
    simp_all only [mul_zero, add_zero, and_self]
    exact ⟨trivial, fun h => le_antisymm ha h⟩
  · have := mul_lt_mul_of_pos_right ht' h
    constructor
    · linarith
    · intro; exfalso; linarith

private theorem interpolate {y z : Y} {e : Bar} {x : ℕ} (h : Inside e x)
    {a b : ℝ} (hl : a ≤ y e.1) (hr : a ≤ y e.2.1)
    (hu : (y e.1 : ℝ) ≤ b) (hv : (y e.2.1 : ℝ) ≤ b) :
    a ≤ line y e x ∧ line y e x ≤ b ∧
    (line y e x ≤ a → (y e.1 : ℝ) = a) ∧ (b ≤ line y e x → (y e.1 : ℝ) = b) ∧
    (y ≤ z → line y e x ≤ line z e x) := by
  have aux (c d k : ℝ) (h₁ : c * (y e.1 : ℝ) + d * (z e.1 : ℝ) ≤ k)
      (h₂ : c * (y e.2.1 : ℝ) + d * (z e.2.1 : ℝ) ≤ k) :
      c * line y e x + d * line z e x ≤ k ∧
      (k ≤ c * line y e x + d * line z e x → c * (y e.1 : ℝ) + d * (z e.1 : ℝ) = k) := by
    let slope := fun w : Y => ((w e.2.1 : ℝ) - w e.1) / (e.2.1 - (e.1 : ℝ))
    let u := c * (y e.1 : ℝ) + d * (z e.1 : ℝ) - k - e.1 * (c * slope y + d * slope z)
    have eq (t : ℝ) : u + t * (c * slope y + d * slope z) =
        c * line y e t + d * line z e t - k := by unfold u slope line; ring
    have h₀ := h.1.trans h.2
    have hh := between (t := (x : ℝ)) (a := e.1) (b := e.2.1)
      (by exact_mod_cast h.1) (by exact_mod_cast h.2) (u := u) (v := c * slope y + d * slope z)
      (by rw [eq, atEnd h₀ y (.inl rfl), atEnd h₀ z (.inl rfl)]; exact sub_nonpos.mpr h₁)
      (by rw [eq, atEnd h₀ y (.inr rfl), atEnd h₀ z (.inr rfl)]; exact sub_nonpos.mpr h₂)
    rw [eq, eq, atEnd h₀ y (.inl rfl), atEnd h₀ z (.inl rfl)] at hh
    exact ⟨sub_nonpos.mp hh.1, fun h' => sub_eq_zero.mp (hh.2 (sub_nonneg.mpr h')).1⟩
  have p := aux (-1) 0 (-a) (by linarith) (by linarith)
  have q := aux 1 0 b (by linarith) (by linarith)
  simp only [neg_one_mul, zero_mul, add_zero, one_mul, neg_le_neg_iff, neg_inj] at p q
  refine ⟨p.1, q.1, p.2, q.2, fun hy => ?_⟩
  have hm (i : ℕ) : (y i : ℝ) ≤ z i := hy i
  simpa [← sub_eq_add_neg] using (aux 1 (-1) 0
    (by simp [← sub_eq_add_neg, hm]) (by simp [← sub_eq_add_neg, hm])).1

private def Bounds (s : List Bar) (y : Y) (x : ℕ) (l u : ℝ) : Prop :=
  (l = 0 ∨ ∃ e, Below s x e ∧ line y e x = l) ∧
  (u = 1 ∨ ∃ e, Above s x e ∧ line y e x = u) ∧
  0 ≤ l ∧ u ≤ 1 ∧ (∀ e, Below s x e → line y e x ≤ l) ∧
  (∀ e, Above s x e → u ≤ line y e x)

private theorem interp (y z : Y) {e : Bar} {x : ℕ} (h : Inside e x) :
    0 ≤ line y e x ∧ line y e x ≤ 1 ∧
    (line y e x ≤ 0 → (y e.1 : ℝ) = 0) ∧ (1 ≤ line y e x → (y e.1 : ℝ) = 1) ∧
    (y ≤ z → line y e x ≤ line z e x) :=
  interpolate h (y _).2.1 (y _).2.1 (y _).2.2 (y _).2.2

private theorem bounds (s : List Bar) (y : Y) (x : ℕ) :
    ∃ l u : ℝ, Bounds s y x l u ∧ l ≤ 1 ∧ 0 ≤ u := by
  classical
  let a := insert (0 : ℝ) ((s.toFinset.filter (Below s x)).image fun e => line y e x)
  let b := insert (1 : ℝ) ((s.toFinset.filter (Above s x)).image fun e => line y e x)
  have ha (r : ℝ) : r ∈ a ↔ r = 0 ∨ ∃ e, Below s x e ∧ line y e x = r := by
    simp only [a, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    exact or_congr Iff.rfl (exists_congr fun e =>
      and_congr (and_iff_right_of_imp fun h => h.1) Iff.rfl)
  have hb (r : ℝ) : r ∈ b ↔ r = 1 ∨ ∃ e, Above s x e ∧ line y e x = r := by
    simp only [b, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    exact or_congr Iff.rfl (exists_congr fun e =>
      and_congr (and_iff_right_of_imp fun h => h.1) Iff.rfl)
  have h₀ := (ha 0).mpr (.inl rfl)
  have h₁ := (hb 1).mpr (.inl rfl)
  obtain ⟨l, hl, hm⟩ := a.exists_max_image id ⟨0, h₀⟩
  obtain ⟨u, hu, hn⟩ := b.exists_min_image id ⟨1, h₁⟩
  rw [ha] at hl
  rw [hb] at hu
  refine ⟨l, u, ⟨hl, hu, hm _ h₀, hn _ h₁,
    fun e he => hm _ ((ha _).mpr (.inr ⟨e, he, rfl⟩)),
    fun e he => hn _ ((hb _).mpr (.inr ⟨e, he, rfl⟩))⟩, ?_, ?_⟩
  · rcases hl with rfl | ⟨e, he, rfl⟩
    · exact zero_le_one
    · exact (interp y y he.2.1).2.1
  · rcases hu with rfl | ⟨e, he, rfl⟩
    · exact zero_le_one
    · exact (interp y y he.2.1).1

private theorem balanced (s : List Bar) :
    ∃ (y : Y) (l u : ℕ → ℝ), ∀ x, Bounds s y x (l x) (u x) ∧
      2 * (y x : ℝ) = l x + u x ∧ 0 < (y x : ℝ) ∧ (y x : ℝ) < 1 := by
  classical
  choose l u h using bounds s
  let F : Y → Y := fun y x => ⟨(l y x + u y x) / 2, by
    obtain ⟨⟨_, _, ha, hb, _, _⟩, hc, hd⟩ := h y x
    exact ⟨by linarith, by linarith⟩⟩
  have mono : Monotone F := by
    intro y z hy x
    obtain ⟨⟨ha, _, _, h₁, _, hb⟩, -⟩ := h y x
    obtain ⟨⟨_, hc, h₀, _, hd, _⟩, -⟩ := h z x
    have hl : l y x ≤ l z x := by
      rcases ha with ha | ⟨e, he, ha⟩
      · exact ha.le.trans h₀
      · exact ha.ge.trans (((interp y z he.2.1).2.2.2.2 hy).trans (hd _ he))
    have hu : u y x ≤ u z x := by
      rcases hc with hc | ⟨e, he, hc⟩
      · exact h₁.trans hc.ge
      · exact (hb _ he).trans (((interp y z he.2.1).2.2.2.2 hy).trans hc.le)
    exact div_le_div_of_nonneg_right (add_le_add hl hu) (by norm_num : (0 : ℝ) ≤ 2)
  let T : Y →o Y := ⟨F, mono⟩
  let y := T.lfp
  have mid (x : ℕ) : 2 * (y x : ℝ) = l y x + u y x := by
    have eq : (l y x + u y x) / 2 = (y x : ℝ) :=
      congrArg Subtype.val (congrFun T.map_lfp x)
    linarith
  refine ⟨y, l y, u y, fun x => ⟨(h y x).1, mid x, ?_⟩⟩
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    obtain ⟨⟨ha, hb, h₀, h₁, _, _⟩, hc, hd⟩ := h y x
    constructor
    · by_contra! hn
      rcases hb with hb | ⟨e, he, hb⟩
      · linarith [mid x]
      exact (ih e.1 he.2.1.1).1.ne' ((interp y y he.2.1).2.2.1 (by linarith [mid x]))
    · by_contra! hn
      rcases ha with ha | ⟨e, he, ha⟩
      · linarith [mid x]
      exact (ih e.1 he.2.1.1).2.ne ((interp y y he.2.1).2.2.2.1 (by linarith [mid x]))

private def Boundary (e f : Bar) (x : ℕ) :=
  (EndPt e x ∧ Inside f x) ∨ (EndPt f x ∧ Inside e x)

private def Different (e f : Bar) := e.1 ≠ f.1 ∨ e.2.1 ≠ f.2.1

private theorem boundary_gap (y : Y) (e f : Bar) (hd : Different e f) (t : ℝ)
    (ha : (e.1 : ℝ) < t) (hb : t < e.2.1) (hc : (f.1 : ℝ) < t) (hd' : t < f.2.1)
    (hg : line y f t ≤ line y e t) :
    ∃ x, Boundary e f x ∧ line y e t - line y f t ≤ line y e x - line y f x := by
  let a := max e.1 f.1
  let b := min e.2.1 f.2.1
  have h₁ : (a : ℝ) < t := by simp [a, ha, hc]
  have h₂ : t < b := by simp [b, hb, hd']
  have hab : a < b := by exact_mod_cast h₁.trans h₂
  have he : e.1 < e.2.1 := by exact_mod_cast ha.trans hb
  have hf : f.1 < f.2.1 := by exact_mod_cast hc.trans hd'
  by_contra! hn
  let k := line y e t - line y f t
  have ends (x : ℕ) (hx : x = a ∨ x = b) :
      line y e x - line y f x ≤ k ∧
      (line y e x - line y f x = k → EndPt e x ∧ EndPt f x) := by
    have h : Boundary e f x ∨ EndPt e x ∧ EndPt f x := by
      unfold Boundary EndPt Inside
      dsimp [a, b] at *
      omega
    rcases h with h | h
    · exact ⟨(hn x h).le, fun eq => absurd eq (hn x h).ne⟩
    · exact ⟨by rw [atEnd he y h.1, atEnd hf y h.2, sub_self]; exact sub_nonneg.mpr hg,
        fun _ => h⟩
  let m := fun g : Bar => ((y g.2.1 : ℝ) - y g.1) / (g.2.1 - (g.1 : ℝ))
  let u := (y e.1 : ℝ) - e.1 * m e - ((y f.1 : ℝ) - f.1 * m f) - k
  have eq (r : ℝ) : u + r * (m e - m f) = line y e r - line y f r - k := by
    unfold u m line
    ring
  have h := (between (u := u) (v := m e - m f) h₁ h₂
    (by rw [eq]; exact sub_nonpos.mpr (ends a (.inl rfl)).1)
    (by rw [eq]; exact sub_nonpos.mpr (ends b (.inr rfl)).1)).2 (by rw [eq, sub_self])
  rw [eq, eq, sub_eq_zero, sub_eq_zero] at h
  have h₃ := (ends a (.inl rfl)).2 h.1
  have h₄ := (ends b (.inr rfl)).2 h.2
  unfold EndPt at h₃ h₄
  unfold Different at hd
  omega

private def Unique (s : List Bar) :=
  ∀ e ∈ s, ∀ f ∈ s, e.1 = f.1 → e.2.1 = f.2.1 → e.2.2 = f.2.2

private def Conflict (s : List Bar) (y : Y) (x : ℕ) (e f : Bar) :=
  Below s x e ∧ Above s x f ∧ line y f x ≤ line y e x

private theorem separated {s : List Bar} (hs : Ordered s) (hu : Unique s) :
    ∃ y : Y, ∀ x e, (Below s x e → line y e x < y x) ∧
      (Above s x e → (y x : ℝ) < line y e x) := by
  classical
  obtain ⟨y, l, u, hy⟩ := balanced s
  suffices ok : ∀ x e f, ¬Conflict s y x e f by
    refine ⟨y, fun x e => ?_⟩
    obtain ⟨⟨ha, hb, _, _, hl, hr⟩, hmid, hpos, hlt⟩ := hy x
    have h : l x < u x := by
      by_contra! hn
      rcases ha with ha | ⟨a, h₁, ha⟩
      · linarith
      rcases hb with hb | ⟨b, h₂, hb⟩
      · linarith
      exact ok x a b ⟨h₁, h₂, by linarith⟩
    constructor
    · exact fun he => (hl e he).trans_lt (by linarith)
    · exact fun he => lt_of_lt_of_le (by linarith) (hr e he)
  let bad := fun p : ℕ × Bar × Bar => Conflict s y p.1 p.2.1 p.2.2
  let gap := fun p : ℕ × Bar × Bar => l p.1 - u p.1
  let width := fun p : ℕ × Bar × Bar => p.2.2.2.2 - p.2.1.2.2
  let C := ((s.map Prod.fst ++ s.map (fun g => g.2.1)).toFinset ×ˢ
    (s.toFinset ×ˢ s.toFinset)).filter bad
  have mem (x : ℕ) (e f : Bar) (h : Conflict s y x e f) : (x, e, f) ∈ C := by
    obtain ⟨g, hg, hgx, -⟩ := h.1.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ?_,
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h.1.1,
        List.mem_toFinset.mpr h.2.1.1⟩⟩, h⟩
    rcases hgx with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  intro x₀ a b h₀
  obtain ⟨p, hp, hm⟩ := C.exists_max_image gap ⟨_, mem _ _ _ h₀⟩
  -- At a conflicting vertex, the two extremal constraints also conflict.
  have improve (x : ℕ) (h : u x ≤ l x) :
      ∃ e f, (x, e, f) ∈ C ∧ line y e x = l x ∧ line y f x = u x := by
    obtain ⟨⟨hl, hr, _, _, _, _⟩, hmid, hpos, hlt⟩ := hy x
    rcases hl with hl | ⟨e, he, hl⟩
    · linarith
    rcases hr with hr | ⟨f, hf, hr⟩
    · linarith
    exact ⟨e, f, mem _ _ _ ⟨he, hf, by linarith⟩, hl, hr⟩
  have nonneg (r : ℕ × Bar × Bar) (hr : r ∈ C) : u r.1 ≤ l r.1 := by
    obtain ⟨he, hf, h⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨_, _, _, _, hl, hu'⟩ := (hy r.1).1
    exact (hu' _ hf).trans (h.trans (hl _ he))
  let D := C.filter fun r => gap r = gap p ∧
    line y r.2.1 r.1 = l r.1 ∧ line y r.2.2 r.1 = u r.1
  obtain ⟨e₀, f₀, hmem, h₁, h₂⟩ := improve _ (nonneg p hp)
  obtain ⟨⟨x, e, f⟩, hx, hw⟩ := D.exists_max_image width
    ⟨(p.1, e₀, f₀), Finset.mem_filter.mpr ⟨hmem, rfl, h₁, h₂⟩⟩
  obtain ⟨hc, hgp, hel, hfu⟩ := Finset.mem_filter.mp hx
  obtain ⟨he, hf, hle⟩ : Conflict s y x e f := (Finset.mem_filter.mp hc).2
  have hr := ranks hs he hf
  have hd : Different e f := by
    unfold Different
    exact or_iff_not_imp_left.mpr fun h h' => hr.ne (hu e he.1 f hf.1 (not_not.mp h) h')
  obtain ⟨z, hz, hgap⟩ := boundary_gap y e f hd x (by exact_mod_cast he.2.1.1)
    (by exact_mod_cast he.2.1.2) (by exact_mod_cast hf.2.1.1)
    (by exact_mod_cast hf.2.1.2) hle
  change line y e x = l x at hel
  change line y f x = u x at hfu
  obtain ⟨⟨_, _, _, _, hl, ht⟩, hmid, -⟩ := hy z
  have hz' : u z ≤ l z ∧ l x - u x ≤ l z - u z := by
    rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [atEnd (hs.1 e he.1) y ha] at hgap
      have := ht f ⟨hf.1, hb, e, he.1, ha, hr⟩
      constructor <;> linarith
    · rw [atEnd (hs.1 f hf.1) y ha] at hgap
      have := hl e ⟨he.1, hb, f, hf.1, ha, hr⟩
      constructor <;> linarith
  have upgrade (a b : Bar) (ha : Below s z a) (hb : Above s z b)
      (ha' : line y a z = l z) (hb' : line y b z = u z) :
      b.2.2 - a.2.2 ≤ f.2.2 - e.2.2 := by
    have hm' := mem z a b ⟨ha, hb, by rw [ha', hb']; exact hz'.1⟩
    have eq := le_antisymm (hm _ hm') (hgp ▸ hz'.2 : gap p ≤ gap (z, a, b))
    exact hw (z, a, b) (Finset.mem_filter.mpr ⟨hm', eq, ha', hb'⟩)
  obtain ⟨a', b', hm', ha', hb'⟩ := improve _ hz'.1
  have hmax := hm _ hm'
  change l x - u x = gap p at hgp
  change l z - u z ≤ gap p at hmax
  obtain ⟨ha, hb, -⟩ : Conflict s y z a' b' := (Finset.mem_filter.mp hm').2
  rcases hz with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [atEnd (hs.1 e he.1) y h₃] at hgap
    have h : Above s z f := ⟨hf.1, h₄, e, he.1, h₃, hr⟩
    have := ht f h
    have w := upgrade a' f ha h ha' (by linarith)
    obtain ⟨g, hg, hg', hg''⟩ := ha.2.2
    rcases hs.2 a' ha.1 g hg e he.1 z hg' h₃ ha.2.1 with q | q <;> omega
  · rw [atEnd (hs.1 f hf.1) y h₃] at hgap
    have h : Below s z e := ⟨he.1, h₄, f, hf.1, h₃, hr⟩
    have := hl e h
    have w := upgrade e b' h hb (by linarith) hb'
    obtain ⟨g, hg, hg', hg''⟩ := hb.2.2
    rcases hs.2 b' hb.1 g hg f hf.1 z hg' h₃ hb.2.1 with q | q <;> omega

private def Joins (e : Bar) (x z : ℕ) : Prop :=
  (x = e.1 ∧ z = e.2.1) ∨ (x = e.2.1 ∧ z = e.1)

private noncomputable def point (y : Y) (x : ℕ) : ℝ × ℝ := (x, y x)

private theorem onLine {x z : ℕ} {e : Bar} {p : ℝ × ℝ} {y : Y} (he : e.1 < e.2.1)
    (h : Joins e x z) (hp : p ∈ Segment (point y x) (point y z)) :
    p.2 = line y e p.1 ∧
    ((p = point y x ∨ p = point y z) ∨ (e.1 : ℝ) < p.1 ∧ p.1 < e.2.1) := by
  obtain ⟨t, ht, hu, hx, hz⟩ := hp
  change p.1 = (x : ℝ) + t * ((z : ℝ) - x) at hx
  change p.2 = (y x : ℝ) + t * ((y z : ℝ) - y x) at hz
  have ends : EndPt e x ∧ EndPt e z := by unfold EndPt; unfold Joins at h; tauto
  constructor
  · rw [hz, hx, ← atEnd he y ends.1, ← atEnd he y ends.2]
    unfold line
    ring
  rcases ht.eq_or_lt with ht | ht
  · left; left; exact Prod.ext (by simpa [point, ← ht] using hx) (by simpa [point, ← ht] using hz)
  rcases hu.eq_or_lt with hu | hu
  · left; right; exact Prod.ext (by simpa [point, hu] using hx) (by simpa [point, hu] using hz)
  right
  have hlt : (e.1 : ℝ) < e.2.1 := by exact_mod_cast he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;>
    nlinarith [mul_pos ht (sub_pos.mpr hlt), mul_pos (sub_pos.mpr hu) (sub_pos.mpr hlt)]

private theorem draw {V : Type} {G : SimpleGraph V} {s : List Bar} (hs : Ordered s)
    (hu : Unique s) (X : V → ℕ) (hi : Function.Injective X)
    (cover : ∀ a b, G.Adj a b → ∃ e ∈ s, Joins e (X a) (X b)) : G.IsPlanar := by
  obtain ⟨y, hy⟩ := separated hs hu
  have inj : Function.Injective (point y ∘ X) := by
    intro a b h
    exact hi (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))
  have strict {e f : Bar} (he : e ∈ s) (hf : f ∈ s) (hr : e.2.2 ≤ f.2.2)
      {x : ℕ} (hx : Boundary e f x) : line y e x < line y f x := by
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [atEnd (hs.1 e he) y ha]
      refine (hy x f).2 ⟨hf, hb, e, he, ha, ?_⟩
      rcases hs.2 f hf e he e he x ha ha hb with h | h <;> omega
    · rw [atEnd (hs.1 f hf) y ha]
      refine (hy x e).1 ⟨he, hb, f, hf, ha, ?_⟩
      rcases hs.2 e he f hf f hf x ha ha hb with h | h <;> omega
  have endpoint {a b : V} {p : ℝ × ℝ} (hab : G.Adj a b)
      (hp : p ∈ Segment (point y (X a)) (point y (X b))) {f : Bar} (hf : f ∈ s)
      (hpf : p.2 = line y f p.1) (hl : (f.1 : ℝ) < p.1) (hr : p.1 < f.2.1) :
      ∃ e ∈ s, Joins e (X a) (X b) ∧ p.2 = line y e p.1 ∧
        (e.1 : ℝ) < p.1 ∧ p.1 < e.2.1 := by
    obtain ⟨e, he, hj⟩ := cover a b hab
    obtain ⟨h, h'⟩ := onLine (hs.1 e he) hj hp
    refine ⟨e, he, hj, h, h'.resolve_left ?_⟩
    intro h''
    obtain ⟨x, rfl, hx⟩ : ∃ x, p = point y x ∧ EndPt e x := by
      unfold Joins at hj
      rcases h'' with h' | h'
      · exact ⟨_, h', by unfold EndPt; tauto⟩
      · exact ⟨_, h', by unfold EndPt; tauto⟩
    have hxf : Inside f x :=
      ⟨by exact_mod_cast (show (f.1 : ℝ) < x from hl),
       by exact_mod_cast (show (x : ℝ) < f.2.1 from hr)⟩
    rcases le_total e.2.2 f.2.2 with hle | hle
    · exact (strict he hf hle (.inl ⟨hx, hxf⟩)).ne (h.symm.trans hpf)
    · exact (strict hf he hle (.inr ⟨hx, hxf⟩)).ne (hpf.symm.trans h)
  have hit {a b c d : V} {p : ℝ × ℝ} (hab : G.Adj a b) (hcd : G.Adj c d)
      (hne : ({a, b} : Set V) ≠ {c, d})
      (hp : p ∈ Segment (point y (X a)) (point y (X b)))
      (hq : p ∈ Segment (point y (X c)) (point y (X d))) :
      p = point y (X c) ∨ p = point y (X d) := by
    obtain ⟨f, hf, hj⟩ := cover c d hcd
    obtain ⟨h, h'⟩ := onLine (hs.1 f hf) hj hq
    apply h'.resolve_right
    rintro ⟨hl, hr⟩
    obtain ⟨e, he, hk, hpe, ha, hb⟩ := endpoint hab hp hf h hl hr
    have hd : Different e f := by
      by_contra hn
      apply hne
      unfold Different at hn
      push Not at hn
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hi.eq_iff]
      unfold Joins at hj hk
      grind
    rcases le_total e.2.2 f.2.2 with hle | hle
    · obtain ⟨x, hx, hx'⟩ := boundary_gap y e f hd _ ha hb hl hr (h.symm.trans hpe).le
      exact (strict he hf hle hx).not_ge (sub_nonneg.mp ((sub_nonneg.mpr
        (h.symm.trans hpe).le).trans hx'))
    · have hd' : Different f e := hd.imp Ne.symm Ne.symm
      obtain ⟨x, hx, hx'⟩ := boundary_gap y f e hd' _ hl hr ha hb (hpe.symm.trans h).le
      exact (strict hf he hle hx).not_ge (sub_nonneg.mp ((sub_nonneg.mpr
        (hpe.symm.trans h).le).trans hx'))
  refine .inr ⟨_, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  intro a b c d hab hcd hne p hp
  exact ⟨hit hcd hab (Ne.symm hne) hp.2 hp.1, hit hab hcd hne hp.1 hp.2⟩

/-! ## Extracting a finite order from a drawing -/

-- Delete the element with the least key. Its predecessors precede all its successors,
-- so we can insert it just past the last predecessor in an ordering of the remainder.
private theorem numbering {A : Type} (R : A → A → Prop) (key : A → ℝ)
    (irr : ∀ a, ¬R a a) (s : Finset A)
    (step : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, key b ≤ key a → key b ≤ key c →
      R a b → R b c → R a c) :
    ∃ r : A → ℕ, (∀ a ∈ s, r a < s.card) ∧ ∀ a ∈ s, ∀ b ∈ s, R a b → r a < r b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 0, by simp [h]⟩
    obtain ⟨b, hb, least⟩ := s.exists_min_image key h
    let t := s.erase b
    have sub : t ⊆ s := Finset.erase_subset _ _
    have card : s.card = t.card + 1 := (Finset.card_erase_add_one hb).symm
    obtain ⟨r, hr, mono⟩ := ih t (Finset.erase_ssubset hb) fun a ha d hd c hc =>
      step a (sub ha) d (sub hd) c (sub hc)
    let lower := t.filter fun a => R a b
    let k := lower.sup fun a => r a + 1
    have hk : k ≤ t.card := Finset.sup_le fun a ha =>
      hr a (Finset.mem_filter.mp ha).1
    let shift := fun n : ℕ => if n < k then n else n + 1
    refine ⟨fun a => if a = b then k else shift (r a), ?_, ?_⟩
    · intro a ha
      dsimp only
      by_cases hab : a = b
      · rw [ite_eq_left hab, card]
        omega
      have := hr a (Finset.mem_erase.mpr ⟨hab, ha⟩)
      rw [ite_eq_right hab, card]
      unfold shift
      split <;> omega
    intro a ha c hc hac
    dsimp only
    by_cases hab : a = b
    · subst a
      have hcb : c ≠ b := fun e => irr b (e ▸ hac)
      have hle : k ≤ r c := by
        apply Finset.sup_le
        intro d hd
        obtain ⟨hd, hdb⟩ := Finset.mem_filter.mp hd
        exact mono d hd c (Finset.mem_erase.mpr ⟨hcb, hc⟩)
          (step d (sub hd) b hb c hc (least d (sub hd)) (least c hc) hdb hac)
      rw [ite_eq_left rfl, ite_eq_right hcb]
      unfold shift
      rw [ite_eq_right (not_lt.mpr hle)]
      omega
    have hat : a ∈ t := Finset.mem_erase.mpr ⟨hab, ha⟩
    rw [ite_eq_right hab]
    by_cases hcb : c = b
    · subst c
      have hlt : r a < k := Finset.le_sup (f := fun a => r a + 1)
        (show a ∈ lower from Finset.mem_filter.mpr ⟨hat, hac⟩)
      rw [ite_eq_left rfl]
      unfold shift
      rw [ite_eq_left hlt]
      exact hlt
    rw [ite_eq_right hcb]
    have := mono a hat c (Finset.mem_erase.mpr ⟨hcb, hc⟩) hac
    unfold shift
    split <;> split <;> omega

section Sweep

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private def Forward (e : V × V) := G.Adj e.1 e.2 ∧ D.x e.1 < D.x e.2

private def OpenSpan (e : V × V) (t : ℝ) := D.x e.1 < t ∧ t < D.x e.2

private def Under (e f : V × V) :=
  ∃ t, D.x e.1 ≤ t ∧ t ≤ D.x e.2 ∧ D.x f.1 ≤ t ∧ t ≤ D.x f.2 ∧
    (OpenSpan D e t ∨ OpenSpan D f t) ∧ D.height e.1 e.2 t < D.height f.1 f.2 t

private theorem disjointAt {e f : V × V} (he : Forward D e) (hf : Forward D f)
    (hne : e ≠ f) {t : ℝ} (ha : D.x e.1 ≤ t) (hb : t ≤ D.x e.2)
    (hc : D.x f.1 ≤ t) (hd : t ≤ D.x f.2) (ho : OpenSpan D e t ∨ OpenSpan D f t) :
    D.height e.1 e.2 t ≠ D.height f.1 f.2 t := by
  intro eq
  have hdiff : e.1 ≠ f.1 ∨ e.2 ≠ f.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  obtain ⟨v, hv, hw, hx⟩ := D.height_eq_imp_shared he.1 hf.1 he.2 hf.2 hdiff ha hb hc hd eq
  rcases ho with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rcases hv with rfl | rfl <;> linarith
  · rcases hw with rfl | rfl <;> linarith

-- Moving the sweep line through the common interior preserves a strict comparison.
private theorem underAt {e f : V × V} (he : Forward D e) (hf : Forward D f)
    (h : Under D e f) {t : ℝ} (ht : OpenSpan D e t) (ht' : OpenSpan D f t) :
    D.height e.1 e.2 t < D.height f.1 f.2 t := by
  obtain ⟨s, ha, hb, hc, hd, ho, hlt⟩ := h
  have hne : e ≠ f := by rintro rfl; exact lt_irrefl _ hlt
  have aux (z : ℝ) (hz : s ≤ z ∧ z ≤ t ∨ t ≤ z ∧ z ≤ s) :
      D.height e.1 e.2 z ≠ D.height f.1 f.2 z := by
    rcases ht with ⟨hu, hv⟩
    rcases ht' with ⟨hw, hx⟩
    by_cases eq : z = s
    · exact eq ▸ hlt.ne
    have hez : OpenSpan D e z := by
      rcases lt_or_gt_of_ne eq with h | h <;> rcases hz with h' | h' <;>
        constructor <;> linarith
    have hfz : OpenSpan D f z := by
      rcases lt_or_gt_of_ne eq with h | h <;> rcases hz with h' | h' <;>
        constructor <;> linarith
    exact disjointAt D he hf hne hez.1.le hez.2.le hfz.1.le hfz.2.le (.inl hez)
  rcases le_total s t with h | h
  · exact (D.height_lt_iff h fun z a b => aux z (.inl ⟨a, b⟩)).mp hlt
  · exact (D.height_lt_iff h fun z a b => aux z (.inr ⟨a, b⟩)).mpr hlt

private theorem sweepRanks (s : Finset (V × V)) (hs : ∀ e ∈ s, Forward D e) :
    ∃ r : V × V → ℕ, (∀ e ∈ s, r e < s.card) ∧
      ∀ e ∈ s, ∀ f ∈ s, Under D e f → r e < r f := by
  apply numbering (Under D) (fun e => D.x e.2) _ s
  · intro e he f hf g hg hfe hfg hef hfg'
    obtain ⟨a, ha, -, -, ha', hoa, -⟩ := id hef
    obtain ⟨b, -, hb, hb', -, hob, -⟩ := id hfg'
    have h₁ : D.x e.1 < D.x f.2 := by
      rcases hoa with h | h
      · exact h.1.trans_le ha'
      · exact ha.trans_lt h.2
    have h₂ : D.x g.1 < D.x f.2 := by
      rcases hob with h | h
      · exact hb'.trans_lt h.2
      · exact h.1.trans_le hb
    obtain ⟨t, ht, htf⟩ := exists_between (max_lt (max_lt h₁ h₂) (hs f hf).2)
    obtain ⟨h, hft⟩ := max_lt_iff.mp ht
    have te : OpenSpan D e t := ⟨(max_lt_iff.mp h).1, htf.trans_le hfe⟩
    have tf : OpenSpan D f t := ⟨hft, htf⟩
    have tg : OpenSpan D g t := ⟨(max_lt_iff.mp h).2, htf.trans_le hfg⟩
    exact ⟨t, te.1.le, te.2.le, tg.1.le, tg.2.le, .inl te,
      (underAt D (hs e he) (hs f hf) hef te tf).trans
        (underAt D (hs f hf) (hs g hg) hfg' tf tg)⟩
  · rintro e ⟨_, _, _, _, _, _, h⟩
    exact lt_irrefl _ h

private theorem listBars (es : List (V × V)) (hs : ∀ e ∈ es, Forward D e)
    (X : V → ℕ) (hi : Function.Injective X) (hx : ∀ a b, D.x a < D.x b ↔ X a < X b) :
    ∃ s : List Bar, Ordered s ∧ Unique s ∧ s.length = es.length ∧
      (∀ e ∈ es, ∃ g ∈ s, g.1 = X e.1 ∧ g.2.1 = X e.2) ∧
      ∀ g ∈ s, ∃ e ∈ es, g.1 = X e.1 ∧ g.2.1 = X e.2 ∧ g.2.2 < es.length := by
  classical
  obtain ⟨r, hr, hlt⟩ := sweepRanks D es.toFinset (fun e he => hs e (List.mem_toFinset.mp he))
  let B := fun e : V × V => (X e.1, X e.2, r e)
  have hpoint (f : V × V) (hf : f ∈ es) (x : ℕ) (h : EndPt (B f) x) :
      ∃ v, X v = x ∧ D.x f.1 ≤ D.x v ∧ D.x v ≤ D.x f.2 ∧
        D.height f.1 f.2 (D.x v) = D.y v := by
    rcases h with h | h
    · exact ⟨f.1, h.symm, le_rfl, (hs f hf).2.le, D.height_left ..⟩
    · exact ⟨f.2, h.symm, (hs f hf).2.le, le_rfl, D.height_right (hs f hf).1.ne⟩
  refine ⟨es.map B, ⟨?_, ?_⟩, ?_, List.length_map _, ?_, ?_⟩
  · intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact (hx ..).mp (hs e he).2
  · intro a ha b hb c hc x hbx hcx hax
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    obtain ⟨v, rfl, hfl, hfr, hfy⟩ := hpoint f hf x hbx
    obtain ⟨w, hw, hgl, hgr, hgy⟩ := hpoint g hg _ hcx
    have := hi hw
    subst w
    have hoe : OpenSpan D e (D.x v) := ⟨(hx ..).mpr hax.1, (hx ..).mpr hax.2⟩
    have hne : e ≠ f := by
      rintro rfl
      exact hbx.elim hax.1.ne' hax.2.ne
    have ne := disjointAt D (hs e he) (hs f hf) hne hoe.1.le hoe.2.le hfl hfr (.inl hoe)
    have lt (i j : V × V) (hi : i ∈ es) (hj : j ∈ es) :=
      hlt i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj)
    rcases ne.lt_or_gt with h | h
    · right
      exact ⟨lt e f he hf ⟨_, hoe.1.le, hoe.2.le, hfl, hfr, .inl hoe, h⟩,
        lt e g he hg ⟨_, hoe.1.le, hoe.2.le, hgl, hgr, .inl hoe, by rwa [hgy, ← hfy]⟩⟩
    · left
      exact ⟨lt f e hf he ⟨_, hfl, hfr, hoe.1.le, hoe.2.le, .inr hoe, h⟩,
        lt g e hg he ⟨_, hgl, hgr, hoe.1.le, hoe.2.le, .inr hoe, by rwa [hgy, ← hfy]⟩⟩
  · intro a ha b hb h₁ h₂
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    exact congrArg r (Prod.ext (hi h₁) (hi h₂))
  · exact fun e he => ⟨B e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl⟩
  · intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact ⟨e, he, rfl, rfl, (hr e (List.mem_toFinset.mpr he)).trans_le
      (List.toFinset_card_le es)⟩

end Sweep

/-! ## Sparse certificates -/

private abbrev Layout := Edges × List Bar

private def Consistent (vs : Edges) :=
  ∀ a ∈ vs, ∀ b ∈ vs, (a.1 = b.1 ↔ a.2 = b.2)

private def Accounts (c : Layout) (p : Edge) :=
  ∃ a ∈ c.1, ∃ b ∈ c.1, ∃ e ∈ c.2, a.1 = p.1 ∧ b.1 = p.2 ∧ Joins e a.2 b.2

private def Valid (es : Edges) (c : Layout) :=
  Ordered c.2 ∧ Unique c.2 ∧ Consistent c.1 ∧ ∀ p ∈ es, Accounts c p

-- Extend the coordinate table by placing all missing vertices beyond its largest entry.
private theorem extendTable {vs : Edges} (h : Consistent vs) :
    ∃ X : ℕ → ℕ, Function.Injective X ∧ ∀ p ∈ vs, X p.1 = p.2 := by
  classical
  let m := vs.toFinset.sup Prod.snd
  have le (p : Edge) (hp : p ∈ vs) : p.2 ≤ m :=
    Finset.le_sup (f := Prod.snd) (List.mem_toFinset.mpr hp)
  have ex (a : ℕ) : ∃ x, (a, x) ∈ vs ∨ (x = m + 1 + a ∧ ∀ y, (a, y) ∉ vs) := by
    by_cases ha : ∃ x, (a, x) ∈ vs
    · exact ha.imp fun _ hx => .inl hx
    · exact ⟨_, .inr ⟨rfl, not_exists.mp ha⟩⟩
  choose X hx using ex
  refine ⟨X, ?_, ?_⟩
  · intro a b eq
    rcases hx a with ha | ⟨ha, -⟩ <;> rcases hx b with hb | ⟨hb, -⟩
    · exact (h _ ha _ hb).mpr eq
    · have t : X a ≤ m := le _ ha
      omega
    · have t : X b ≤ m := le _ hb
      omega
    · omega
  · rintro ⟨a, y⟩ hy
    rcases hx a with ha | ⟨-, ha⟩
    · exact (h _ ha _ hy).mp rfl
    · exact (ha y hy).elim

private theorem layout_planar {i : DominatingSetInstance} {c : Layout} (h : Valid i.2.1 c) :
    (Graph i).IsPlanar := by
  obtain ⟨ho, hu, ht, lines⟩ := h
  obtain ⟨X, hi, hx⟩ := extendTable ht
  apply draw ho hu (fun a : Fin i.1 => X a.val) (hi.comp Fin.val_injective)
  have get (u v : ℕ) (he : (u, v) ∈ i.2.1) : ∃ e ∈ c.2, Joins e (X u) (X v) := by
    obtain ⟨a, ha, b, hb, e, ee, h₁, h₂, hj⟩ := lines _ he
    change a.1 = u at h₁
    change b.1 = v at h₂
    exact ⟨e, ee, by rwa [← h₁, ← h₂, hx _ ha, hx _ hb]⟩
  intro a b hab
  rcases hab.2 with h | h
  · exact get _ _ h
  · obtain ⟨e, he, hj⟩ := get _ _ h
    exact ⟨e, he, hj.elim (fun t => .inr t.symm) (fun t => .inl t.symm)⟩

private theorem size_layout {c : Layout} {m : ℕ}
    (hv : c.1.length ≤ 2 * m) (he : c.2.length ≤ m)
    (hp : ∀ p ∈ c.1, p.1.size ≤ m ∧ p.2.size ≤ m)
    (hq : ∀ g ∈ c.2, g.1.size ≤ m ∧ g.2.1.size ≤ m ∧ g.2.2.size ≤ m) :
    (bitEncode c).length ≤ 40 * (m + 1) ^ 2 := by
  have col : (bitEncode c.1).length ≤ 2 * m * (6 * m + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    refine le_trans (List.sum_le_length_nsmul _ (6 * m + 3) ?_) ?_
    · intro n hn
      obtain ⟨p, h, rfl⟩ := List.mem_map.mp hn
      obtain ⟨ha, hb⟩ := hp _ h
      omega
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hv
  have bars (s : List Bar) (hs : ∀ g ∈ s,
      g.1.size ≤ m ∧ g.2.1.size ≤ m ∧ g.2.2.size ≤ m) :
      (bitEncode s).length ≤ s.length * (10 * m + 5) := by
    induction s with
    | nil => exact Nat.zero_le _
    | cons g s ih =>
      have h := ih fun f hf => hs _ (List.mem_cons_of_mem _ hf)
      obtain ⟨h₁, h₂, h₃⟩ := hs g List.mem_cons_self
      change (delimit (delimit (Computability.encodeNat g.1) ++ bitEncode g.2) ++
        bitEncode s).length ≤ _
      rw [List.length_append, length_delimit, List.length_append, length_delimit,
        BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.add_mul, one_mul]
      omega
  have bound := (bars c.2 hq).trans (Nat.mul_le_mul_right _ he)
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith


open Cslib.Complexity.FramedCNF in
private theorem planar_layout {x : Bits} {i : DominatingSetInstance} (hd : bitDecode x = some i)
    (hw : DominatingSet.WellFormed i) (hn : 0 < i.1) (hp : (Graph i).IsPlanar) :
    ∃ c, Valid i.2.1 c ∧ (bitEncode c).length ≤ 40 * (x.length + 1) ^ 2 := by
  classical
  have hlen : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
  have hsize : i.1.size ≤ x.length := by
    obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hd
    have h := length_normalizeNat_le a
    have he : Computability.decodeNat a = i.1 := Option.some.inj ha
    rw [normalizeNat_eq_encode_decode, he, BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  let instVertices : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  obtain ⟨D⟩ := drawing_of_planar hp
  obtain ⟨X, hX, mono⟩ := numbering (fun a b => D.x a < D.x b) D.x
    (fun a => lt_irrefl _) Finset.univ (fun _ _ _ _ _ _ _ _ h k => h.trans k)
  have strict (a b : Fin i.1) := mono a (Finset.mem_univ _) b (Finset.mem_univ _)
  have hi : Function.Injective X := by
    intro a b eq
    rcases lt_trichotomy (D.x a) (D.x b) with h | h | h
    · exact ((strict a b h).ne eq).elim
    · exact D.xinj h
    · exact ((strict b a h).ne eq.symm).elim
  have ho (a b : Fin i.1) : D.x a < D.x b ↔ X a < X b := by
    refine ⟨strict _ _, fun h => ?_⟩
    exact (lt_or_gt_of_ne (D.xinj.ne (fun e => h.ne (congrArg X e)))).resolve_right
      fun h' => h.not_ge (strict b a h').le
  have orient (p : {p // p ∈ i.2.1}) :
      ∃ e : Fin i.1 × Fin i.1, Forward D e ∧
        ((e.1.val = p.val.1 ∧ e.2.val = p.val.2) ∨
          (e.2.val = p.val.1 ∧ e.1.val = p.val.2)) := by
    obtain ⟨ha, hb, hne, -⟩ := hw.2 p.val p.property
    let a : Fin i.1 := ⟨p.val.1, ha⟩
    let b : Fin i.1 := ⟨p.val.2, hb⟩
    have hab : (Graph i).Adj a b := ⟨fun e => hne (congrArg Fin.val e), .inl p.property⟩
    rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with h | h
    · exact ⟨(a, b), ⟨hab, h⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), ⟨hab.symm, h⟩, .inr ⟨rfl, rfl⟩⟩
  choose edge hedge using orient
  let es := i.2.1.attach.map edge
  have hs : ∀ e ∈ es, Forward D e := by
    intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact (hedge p).1
  have hm : es.length ≤ x.length := by simpa [es] using hlen
  obtain ⟨s, hs₁, hs₂, hls, hget, hback⟩ := listBars D es hs X hi ho
  let vertices := es.map Prod.fst ++ es.map Prod.snd
  let row := fun a : Fin i.1 => (a.val, X a)
  let vs := vertices.map row
  refine ⟨(vs, s), ⟨hs₁, hs₂, ?_, ?_⟩, ?_⟩
  · intro p hp q hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
    exact Fin.val_injective.eq_iff.trans hi.eq_iff.symm
  · intro p h
    let q : {p // p ∈ i.2.1} := ⟨p, h⟩
    have he : edge q ∈ es := List.mem_map.mpr ⟨q, List.mem_attach _ _, rfl⟩
    obtain ⟨g, hg, gl, gr⟩ := hget _ he
    have ha : row (edge q).1 ∈ vs := List.mem_map.mpr
      ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩), rfl⟩
    have hb : row (edge q).2 ∈ vs := List.mem_map.mpr
      ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩), rfl⟩
    rcases (hedge q).2 with h | h
    · exact ⟨_, ha, _, hb, g, hg, h.1, h.2, .inl ⟨gl.symm, gr.symm⟩⟩
    · exact ⟨_, hb, _, ha, g, hg, h.1, h.2, .inr ⟨gr.symm, gl.symm⟩⟩
  · have small (v : Fin i.1) : (X v).size ≤ x.length := by
      have h : X v < i.1 := by simpa using hX v (Finset.mem_univ _)
      exact (Nat.size_le_size h.le).trans hsize
    apply size_layout
    · change vs.length ≤ _
      simp only [vs, vertices, List.length_map, List.length_append]
      omega
    · exact hls.le.trans hm
    · intro p h
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact ⟨(Nat.size_le_size v.isLt.le).trans hsize, small v⟩
    · intro g h
      obtain ⟨e, -, ha, hb, hr⟩ := hback g h
      exact ⟨ha ▸ small e.1, hb ▸ small e.2,
        Nat.size_le.mpr ((hr.trans_le hm).trans Nat.lt_two_pow_self)⟩

/-! ## Polynomial-time tests on the two tables -/

section Tests

variable {A : Type} [BitstringEncoding A]

private theorem testImp {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem testEnds {e f g : A → Bar} (he : Reads e) (hf : Reads f) (hg : Reads g) :
    Test (fun a => ∀ x, EndPt (f a) x → EndPt (g a) x → Inside (e a) x →
      ((f a).2.2 < (e a).2.2 ∧ (g a).2.2 < (e a).2.2) ∨
      ((e a).2.2 < (f a).2.2 ∧ (e a).2.2 < (g a).2.2)) := by
  have side := ((hf.snd.snd.lt he.snd.snd).both (hg.snd.snd.lt he.snd.snd)).either
    ((he.snd.snd.lt hf.snd.snd).both (he.snd.snd.lt hg.snd.snd))
  have atX {x : A → ℕ} (h : Reads x) := testImp
    ((h.eq hg.fst).either (h.eq hg.snd.fst))
    (testImp ((he.fst.lt h).both (h.lt he.snd.fst)) side)
  have ends (b : Bar) (P : ℕ → Prop) : (∀ x, EndPt b x → P x) ↔ P b.1 ∧ P b.2.1 := by
    simp only [EndPt, or_imp, forall_and, forall_eq]
  simp only [ends]
  exact (atX hf.fst).both (atX hf.snd.fst)

private theorem testBars {s : A → List Bar} (hs : Reads s) :
    Test (fun a => Ordered (s a) ∧ Unique (s a)) := by
  have e := (readsId (X := A × Bar)).snd
  have f := (readsId (X := (A × Bar) × Bar)).snd
  have g := (readsId (X := ((A × Bar) × Bar) × Bar)).snd
  unfold Ordered Unique
  refine Test.both (Test.both (hs.allEntries (e.fst.lt e.snd.fst)) ?_) ?_
  · refine hs.allEntries (hs.weaken.allEntries (hs.weaken.weaken.allEntries ?_))
    exact testEnds e.weaken.weaken f.weaken g
  · refine hs.allEntries (hs.weaken.allEntries ?_)
    exact testImp (e.fst.weaken.eq f.fst) (testImp (e.snd.fst.weaken.eq f.snd.fst)
      (e.snd.snd.weaken.eq f.snd.snd))

private theorem testTable {vs : A → Edges} (hv : Reads vs) :
    Test (fun a => Consistent (vs a)) := by
  have p := (readsId (X := A × Edge)).snd
  have q := (readsId (X := (A × Edge) × Edge)).snd
  unfold Consistent
  refine hv.allEntries (hv.weaken.allEntries ?_)
  have h := p.fst.weaken.eq q.fst
  have k := p.snd.weaken.eq q.snd
  simpa only [iff_iff_implies_and_implies] using (testImp h k).both (testImp k h)

private theorem testAccount {c : A → Layout} {p : A → Edge} (hc : Reads c) (hp : Reads p) :
    Test (fun a => Accounts (c a) (p a)) := by
  have a := (readsId (X := A × Edge)).snd
  have b := (readsId (X := (A × Edge) × Edge)).snd
  have g := (readsId (X := ((A × Edge) × Edge) × Bar)).snd
  unfold Accounts
  refine hc.fst.someEntry (hc.fst.weaken.someEntry (hc.snd.weaken.weaken.someEntry ?_))
  exact (a.fst.weaken.weaken.eq hp.fst.weaken.weaken.weaken).both
    ((b.fst.weaken.eq hp.snd.weaken.weaken.weaken).both
      (((a.snd.weaken.weaken.eq g.fst).both (b.snd.weaken.eq g.snd.fst)).either
        ((a.snd.weaken.weaken.eq g.snd.fst).both (b.snd.weaken.eq g.fst))))

private theorem testValid : Test (fun q : DominatingSetInstance × Layout =>
    Valid q.1.2.1 q.2) := by
  have q := readsId (X := DominatingSetInstance × Layout)
  unfold Valid
  simp only [← and_assoc]
  exact ((testBars q.snd.snd).both (testTable q.snd.fst)).both
    (q.fst.snd.fst.allEntries (testAccount q.snd.weaken readsId.snd))

end Tests

/-! ## Combining the certificates -/

open ThreeColorabilityGirthNine (girthTest polyGirthTest edgeFrames_eq shortCycle_iff)
open DominatingSetBipartiteMaxDegreeThree
  (dominatingSetBipartiteMaxDegreeThreeDec dominatingSetBipartiteMaxDegreeThree_mem_NP)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private def check (p : Polynomial ℕ) (R : Bits × Bits → Bool) (F : Bits → Bool)
    (q : Bits × Bits) : Bool :=
  let w := firstFrame q.2
  let b := afterFrame q.2
  decide (w.length ≤ p.eval q.1.length) && R (q.1, w) && girthTest q.1 &&
    (bitDecode (α := Layout) b).isSome && F (delimit q.1 ++ b)

private theorem polyCheck (p : Polynomial ℕ) {R : Bits × Bits → Bool} {F : Bits → Bool}
    (hr : IsPolyTime R) (hf : IsPolyTime F) : IsPolyTime (check p R F) := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have layout : PolyDecodable Layout := polyDecodable_prod (polyDecodable_list pair)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
  have unpack : IsPolyTime unframeBits := polyBlocks ..
  have x := polyFirstFrame.comp unpack
  have cert := polyAfterFrame.comp unpack
  have w := cert.comp polyFirstFrame
  have b := cert.comp polyAfterFrame
  have len := (polyPair (x.comp (polySize p)) w).comp polyLengthLe
  have base := IsPolyTime.combine Bool.and len ((polyPair x w).comp hr)
  have short := IsPolyTime.combine Bool.and base (x.comp polyGirthTest)
  have guard := IsPolyTime.combine Bool.and short (layout _ b)
  apply polyFromRaw (IsPolyTime.combine Bool.and guard ((polyPack x b).comp hf))
  rintro ⟨u, v⟩
  have enc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [Function.comp_apply, List.length_replicate, enc, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode, check]

private theorem girth_iff {x : Bits} {i : DominatingSetInstance} (hd : bitDecode x = some i)
    (hw : DominatingSet.WellFormed i) : girthTest x = true ↔ 9 ≤ (Graph i).egirth := by
  have he := (decode_pair_fields (decode_pair_fields hd).2).1
  rw [girthTest, edgeFrames_eq he, Bool.not_eq_true']
  exact shortCycle_iff (i := i) hw

private theorem pack_decode {x b : Bits} {i : DominatingSetInstance} {c : Layout}
    (hi : bitDecode x = some i) (hc : bitDecode b = some c) :
    bitDecode (delimit x ++ b) = some (i, c) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hi, hc, Option.map_some]

/-- **DOMINATING SET on planar bipartite graphs of maximum degree 3 and girth at least 9 belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetPlanarBipartiteSubcubicGirthNine_mem_NP :
    dominatingSetPlanarBipartiteSubcubicGirthNineDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨p, R, hr, base⟩ := dominatingSetBipartiteMaxDegreeThree_mem_NP
  obtain ⟨F, hf, spec⟩ := testValid
  refine ⟨p + p + 1 + Polynomial.C 40 * (Polynomial.X + 1) ^ 2,
    check p R F, polyCheck p hr hf, fun x => ?_⟩
  have hb := base x
  unfold dominatingSetBipartiteMaxDegreeThreeDec at hb
  unfold dominatingSetPlanarBipartiteSubcubicGirthNineDec
  cases hd : bitDecode (α := DominatingSetInstance) x with
  | none =>
    rw [hd] at hb
    simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      contradiction
    · rintro ⟨z, -, ⟨⟨⟨hl, ha⟩, -⟩, -⟩, -⟩
      exact hb.mpr ⟨_, hl, ha⟩
  | some i =>
    rw [hd] at hb
    simp only [decide_eq_true_eq] at hb ⊢
    constructor
    · rintro ⟨⟨hw, hk, hle, hp, hbip, hdeg, hg⟩, hdom⟩
      obtain ⟨w, hl, ha⟩ := hb.mp ⟨⟨hw, hk, hle, hbip, hdeg⟩, hdom⟩
      obtain ⟨c, hc, hsize⟩ := planar_layout hd hw (hk.trans_le hle) hp
      refine ⟨delimit w ++ bitEncode c, ?_, ?_⟩
      · rw [List.length_append, length_delimit]
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        omega
      · have hF := (spec _ (i, c) (pack_decode hd (bitDecode_bitEncode c))).mpr hc
        simp only [check, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
          decide_eq_true_eq, bitDecode_bitEncode, Option.isSome_some]
        exact ⟨⟨⟨⟨hl, ha⟩, (girth_iff hd hw).mpr hg⟩, trivial⟩, hF⟩
    · rintro ⟨z, -, hz⟩
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨⟨⟨⟨hl, ha⟩, hg⟩, hc⟩, hF⟩ := hz
      obtain ⟨⟨hw, hk, hle, hbip, hdeg⟩, hdom⟩ := hb.mpr ⟨_, hl, ha⟩
      obtain ⟨c, hdec⟩ := Option.isSome_iff_exists.mp hc
      have hplan := layout_planar (i := i) ((spec _ (i, c) (pack_decode hd hdec)).mp hF)
      exact ⟨⟨hw, hk, hle, hplan, hbip, hdeg, (girth_iff hd hw).mp hg⟩, hdom⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarBipartiteSubcubicGirthNine
