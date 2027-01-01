/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A drawing criterion using unit-width slabs

Vertical bars on the integer abscissas do not contain other nodes. In each open slab
the order of the oblique segments at its two ends is consistent. Some nodes are merely
midpoints used to subdivide long edges; no other edge may use such a node.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Slabs

open SimpleGraph

abbrev Pt := ℤ × ℤ
abbrev RealPt := ℝ × ℝ

def realPt (a : Pt) : RealPt := (a.1, a.2)

theorem realPt_inj : Function.Injective realPt := by
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  simpa [realPt] using h

def same (a b c d : Pt) := a = c ∧ b = d ∨ a = d ∧ b = c

def tip (a b z : Pt) := z = a ∨ z = b

structure Rules where
  node : Pt → Prop
  bar : Pt → Pt → Prop
  ray : Pt → Pt → Prop
  bar_spec : ∀ a b, bar a b → a.1 = b.1 ∧ a.2 < b.2
  clear : ∀ a b z, bar a b → node z → z.1 = a.1 → a.2 ≤ z.2 → z.2 ≤ b.2 → tip a b z
  ray_spec : ∀ a b, ray a b → a.1 % 2 = 0 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)
  ordered : ∀ a b c d, ray a b → ray c d → a.1 = c.1 → b.1 = d.1 → a.2 < c.2 → b.2 ≤ d.2

variable {R : Rules} {a b c d : Pt} {z : RealPt}

def Short (R : Rules) (a b : Pt) := R.node a ∧ R.node b ∧ (R.bar a b ∨ R.ray a b)

def Hits (a b : Pt) (z : RealPt) := z ∈ Segment (realPt a) (realPt b)

theorem hits_symm (h : Hits a b z) : Hits b a z := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · rw [hx]; ring
  · rw [hy]; ring

private theorem slab_interval (h : Hits a b z) :
    (z.1 = a.1 ∧ z.2 = a.2) ∨ (z.1 = b.1 ∧ z.2 = b.2) ∨
      a.1 = b.1 ∨ (a.1 < z.1 ∧ z.1 < b.1) ∨ (b.1 < z.1 ∧ z.1 < a.1) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  simp only [realPt] at hx hy
  rcases h₀.eq_or_lt with he | hl
  · left; simp only [← he, zero_mul, add_zero] at hx hy; exact ⟨hx, hy⟩
  rcases h₁.eq_or_lt with he | hu
  · right; left; simp only [he, one_mul, add_sub_cancel] at hx hy; exact ⟨hx, hy⟩
  right; right
  rcases lt_trichotomy (a.1 : ℝ) b.1 with h | h | h
  · right; left; constructor <;> nlinarith
  · left; exact_mod_cast h
  · right; right; constructor <;> nlinarith

private theorem bar_interval (h : R.bar a b) (hz : Hits a b z) :
    z.1 = a.1 ∧ a.2 ≤ z.2 ∧ z.2 ≤ b.2 := by
  obtain ⟨he, hl⟩ := R.bar_spec _ _ h
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hz
  simp only [realPt] at hx hy
  have h' : (a.2 : ℝ) < b.2 := by exact_mod_cast hl
  refine ⟨by simpa [he] using hx, ?_, ?_⟩ <;> nlinarith

private theorem ray_at (h : R.ray a b) (hz : Hits a b z) (x : ℤ) (hx : z.1 = x) :
    z = realPt a ∨ z = realPt b := by
  obtain ⟨_, hs⟩ := R.ray_spec _ _ h
  rcases slab_interval hz with h | h | h | h | h
  · exact .inl (Prod.ext h.1 h.2)
  · exact .inr (Prod.ext h.1 h.2)
  · omega
  · rw [hx] at h
    norm_cast at h
    omega
  · rw [hx] at h
    norm_cast at h
    omega

private theorem node_at {u : Pt} (h : Short R a b) (hz : Hits a b (realPt u))
    (hu : R.node u) : tip a b u := by
  rcases h.2.2 with hb | hr
  · obtain ⟨hx, hy, hy'⟩ := bar_interval hb hz
    simp only [realPt] at hx hy hy'
    exact R.clear a b u hb hu (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hy')
  · exact (ray_at hr hz u.1 rfl).imp (@realPt_inj u a) (@realPt_inj u b)

private theorem ray_slab (h : R.ray a b) (h' : R.ray c d) (hz : Hits a b z)
    (hz' : Hits c d z) (hne : z ≠ realPt a) (hne' : z ≠ realPt b)
    (hne'' : z ≠ realPt c) (hne''' : z ≠ realPt d) : a.1 = c.1 ∧ b.1 = d.1 := by
  obtain ⟨ha, hb⟩ := R.ray_spec _ _ h
  obtain ⟨hc, hd⟩ := R.ray_spec _ _ h'
  have h1 := slab_interval hz
  have h2 := slab_interval hz'
  have h3 : ∀ x y : ℤ, x < z.1 → z.1 < y → x < y :=
    fun _ _ h₁ h₂ => by exact_mod_cast h₁.trans h₂
  rcases h1 with h | h | h | h | h
  · exact (hne (Prod.ext h.1 h.2)).elim
  · exact (hne' (Prod.ext h.1 h.2)).elim
  · omega
  all_goals
    rcases h2 with h'|h'|h'|h'|h'
    · exact (hne'' (Prod.ext h'.1 h'.2)).elim
    · exact (hne''' (Prod.ext h'.1 h'.2)).elim
    · omega
    all_goals have := h3 _ _ h.1 h'.2; have := h3 _ _ h'.1 h.2; omega

private theorem ray_order (h : R.ray a b) (h' : R.ray c d) (hz : Hits a b z)
    (hz' : Hits c d z) (hx : a.1 = c.1) (hx' : b.1 = d.1)
    (hne : z ≠ realPt a) (hne' : z ≠ realPt b) : a.2 ≤ c.2 ∧ b.2 ≤ d.2 := by
  obtain ⟨t, h₀, h₁, ht, hy⟩ := hz
  obtain ⟨s, _, _, hs, hy'⟩ := hz'
  simp only [realPt] at ht hy hs hy'
  have hlt : 0 < t := h₀.lt_of_ne (by
    rintro he; apply hne; apply Prod.ext <;> simp [realPt, ht, hy, ← he])
  have hgt : t < 1 := h₁.lt_of_ne (by
    rintro he; apply hne'; apply Prod.ext <;> simp [realPt, ht, hy, he])
  have hst : s = t := by
    have hh := (R.ray_spec _ _ h).2
    rw [← hx, ← hx'] at hs
    rcases hh with e | e <;> rw [e] at ht hs <;> push_cast at ht hs <;> linarith
  subst s
  have hle : a.2 ≤ c.2 := by
    by_contra! hca
    have hdb := R.ordered _ _ _ _ h' h hx.symm hx'.symm hca
    have ha : (c.2 : ℝ) < a.2 := by exact_mod_cast hca
    have hb : (d.2 : ℝ) ≤ b.2 := by exact_mod_cast hdb
    nlinarith
  refine ⟨hle, ?_⟩
  rcases hle.eq_or_lt with e | e
  · rw [e] at hy
    by_contra! hdb
    have : (d.2 : ℝ) < b.2 := by exact_mod_cast hdb
    nlinarith
  · exact R.ordered _ _ _ _ h h' hx hx' e

private theorem bars_meet (ha : Short R a b) (hc : Short R c d)
    (h : R.bar a b) (h' : R.bar c d) (hz : Hits a b z) (hz' : Hits c d z)
    (hne : z ≠ realPt a) (hne' : z ≠ realPt b)
    (hne'' : z ≠ realPt c) (hne''' : z ≠ realPt d) : a = c ∧ b = d := by
  obtain ⟨hab, hlt⟩ := R.bar_spec _ _ h
  obtain ⟨hcd, hlt'⟩ := R.bar_spec _ _ h'
  obtain ⟨hx, hya, hyb⟩ := bar_interval h hz
  obtain ⟨hx', hyc, hyd⟩ := bar_interval h' hz'
  have he : a.1 = c.1 := by exact_mod_cast hx.symm.trans hx'
  have hk : a.2 < d.2 := by
    have : (a.2 : ℝ) < d.2 := lt_of_le_of_ne (hya.trans hyd)
      (fun e => hne (Prod.ext hx (le_antisymm (hyd.trans_eq e.symm) hya)))
    exact_mod_cast this
  have hj : c.2 < b.2 := by
    have : (c.2 : ℝ) < b.2 := lt_of_le_of_ne (hyc.trans hyb)
      (fun e => hne'' (Prod.ext hx' (le_antisymm (hyb.trans_eq e.symm) hyc)))
    exact_mod_cast this
  constructor
  · rcases le_total a.2 c.2 with e | e
    · rcases R.clear _ _ _ h hc.1 he.symm e hj.le with hh | hh
      · exact hh.symm
      · subst c; omega
    · rcases R.clear _ _ _ h' ha.1 he e hk.le with hh | hh
      · exact hh
      · subst a; omega
  · rcases le_total b.2 d.2 with e | e
    · rcases R.clear _ _ _ h' ha.2.1 (by omega) hj.le e with hh | hh
      · subst b; omega
      · exact hh
    · rcases R.clear _ _ _ h hc.2.1 (by omega) hk.le e with hh | hh
      · subst d; omega
      · exact hh.symm

theorem short_meet (ha : Short R a b) (hc : Short R c d) (hz : Hits a b z) (hz' : Hits c d z) :
    (a = c ∧ b = d) ∨ ∃ u, z = realPt u ∧ tip a b u ∧ tip c d u := by
  by_cases h₁ : z = realPt a
  · subst z; exact .inr ⟨a, rfl, .inl rfl, node_at hc hz' ha.1⟩
  by_cases h₂ : z = realPt b
  · subst z; exact .inr ⟨b, rfl, .inr rfl, node_at hc hz' ha.2.1⟩
  by_cases h₃ : z = realPt c
  · subst z; exact .inr ⟨c, rfl, node_at ha hz hc.1, .inl rfl⟩
  by_cases h₄ : z = realPt d
  · subst z; exact .inr ⟨d, rfl, node_at ha hz hc.2.1, .inr rfl⟩
  left
  rcases ha.2.2 with h | h <;> rcases hc.2.2 with h'|h'
  · exact bars_meet ha hc h h' hz hz' h₁ h₂ h₃ h₄
  · exact ((ray_at h' hz' _ (bar_interval h hz).1).elim h₃ h₄).elim
  · exact ((ray_at h hz _ (bar_interval h' hz').1).elim h₁ h₂).elim
  · obtain ⟨hx, hy⟩ := ray_slab h h' hz hz' h₁ h₂ h₃ h₄
    obtain ⟨h₅, h₆⟩ := ray_order h h' hz hz' hx hy h₁ h₂
    obtain ⟨h₇, h₈⟩ := ray_order h' h hz' hz hx.symm hy.symm h₃ h₄
    exact ⟨Prod.ext hx (le_antisymm h₅ h₇), Prod.ext hy (le_antisymm h₆ h₈)⟩

structure Layout extends Rules where
  actual : Pt → Prop
  owns : Pt → Pt → Pt → Prop
  reserved : ∀ u a b, owns u a b → ¬actual u
  unique : ∀ u a b c d, owns u a b → owns u c d → same a b c d

variable {L : Layout}

def Span (L : Layout) (a b : Pt) : Prop :=
  ∀ z, Hits a b z → ∃ u v, Short L.toRules u v ∧ Hits u v z ∧
    ∀ p, tip u v p → tip a b p ∨ L.owns p a b ∨ L.owns p b a

theorem Span.flip (h : Span L a b) : Span L b a := by
  intro z hz
  obtain ⟨u, v, hs, he, ht⟩ := h z (hits_symm hz)
  refine ⟨u, v, hs, he, fun p hp => ?_⟩
  specialize ht p hp
  unfold tip at *
  tauto

theorem span_short (h : Short L.toRules a b) : Span L a b :=
  fun _ hz => ⟨a, b, h, hz, fun _ hp => .inl hp⟩

private theorem bisect {p : Pt} (hx : 2 * p.1 = a.1 + b.1) (hy : 2 * p.2 = a.2 + b.2)
    (h : Hits a b z) : Hits a p z ∨ Hits b p z := by
  have hx' : 2 * (p.1 : ℝ) = a.1 + (b.1 : ℝ) := by exact_mod_cast hx
  have hy' : 2 * (p.2 : ℝ) = a.2 + (b.2 : ℝ) := by exact_mod_cast hy
  obtain ⟨t, h₀, h₁, hₓ, hᵧ⟩ := h
  simp only [realPt] at hₓ hᵧ
  rcases le_total (2 * t) 1 with ht | ht
  · left
    refine ⟨2 * t, by linarith, ht, ?_, ?_⟩ <;> simp only [realPt]
    · linear_combination hₓ - t * hx'
    · linear_combination hᵧ - t * hy'
  · right
    refine ⟨2 * (1 - t), by linarith, by linarith, ?_, ?_⟩ <;> simp only [realPt]
    · linear_combination hₓ - (1 - t) * hx'
    · linear_combination hᵧ - (1 - t) * hy'

theorem span_split {p : Pt} (ho : L.owns p a b)
    (hx : 2 * p.1 = a.1 + b.1) (hy : 2 * p.2 = a.2 + b.2)
    (ha : Short L.toRules a p) (hb : Short L.toRules b p) : Span L a b := by
  intro z hz
  rcases bisect hx hy hz with h | h
  · refine ⟨a, p, ha, h, ?_⟩
    rintro q (rfl | rfl)
    · exact .inl (.inl rfl)
    · exact .inr (.inl ho)
  · refine ⟨b, p, hb, h, ?_⟩
    rintro q (rfl | rfl)
    · exact .inl (.inr rfl)
    · exact .inr (.inl ho)

private theorem common_tip {p : Pt} (h₁ : L.actual a) (h₂ : L.actual b)
    (h₃ : L.actual c) (h₄ : L.actual d) (hne : ¬same a b c d)
    (ha : tip a b p ∨ L.owns p a b ∨ L.owns p b a)
    (hc : tip c d p ∨ L.owns p c d ∨ L.owns p d c) : tip a b p ∧ tip c d p := by
  have res := L.reserved p
  have uni := L.unique p
  unfold tip same at *
  grind [same]

theorem span_meet (ha : Span L a b) (hc : Span L c d) (h₁ : L.actual a) (h₂ : L.actual b)
    (h₃ : L.actual c) (h₄ : L.actual d) (hne : ¬same a b c d) (hz : Hits a b z) (hz' : Hits c d z) :
    ∃ u, z = realPt u ∧ tip a b u ∧ tip c d u := by
  obtain ⟨u, v, hs, he, ht⟩ := ha _ hz
  obtain ⟨u', v', hs', he', ht'⟩ := hc _ hz'
  rcases short_meet hs hs' he he' with ⟨rfl, rfl⟩ | ⟨p, hp, hu, hv⟩
  · have hu := common_tip h₁ h₂ h₃ h₄ hne (ht _ (.inl rfl)) (ht' _ (.inl rfl))
    have hv := common_tip h₁ h₂ h₃ h₄ hne (ht _ (.inr rfl)) (ht' _ (.inr rfl))
    have hn : u ≠ v := by
      rintro rfl
      rcases hs.2.2 with h | h
      · exact (lt_irrefl _ (L.bar_spec _ _ h).2)
      · have := (L.ray_spec _ _ h).2; omega
    unfold tip at hu hv
    unfold same at hne
    grind
  · exact ⟨p, hp, common_tip h₁ h₂ h₃ h₄ hne (ht _ hu) (ht' _ hv)⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Slabs
