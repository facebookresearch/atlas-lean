/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonianBook.Ray
import Mathlib.Tactic.Linarith

/-!
# Transporting ray counts along arcs

An arc records endpoints, an allowed vertex set, and the sum of the signed vertical
ray counts along a walk. We can concatenate arcs without choosing a representation of
the walk. In a straight-line planar drawing with distinct vertex abscissae, the endpoint
terms in `edge_diff` telescope. A closed arc has equal counts at the ends of an edge
outside its allowed set. When only the far endpoint is outside, the count there agrees
with that at a near probe from the other endpoint.
-/

namespace MetaMathlibExt.FiveColor.HamiltonianBook

variable {V : Type*} {G : SimpleGraph V}

/-- A walk from `a` to `b` inside the vertex set `S`, with signed vertical ray sum `W`.
The walk may revisit a vertex or have length zero. -/
public inductive Arc (D : Drawing G) (S : Set V) : V → V → (ℝ → ℝ → ℤ) → Prop
  | nil {a} : a ∈ S → Arc D S a a 0
  | edge {a b} : a ∈ S → b ∈ S → G.Adj a b → Arc D S a b (rayEdge D a b)
  | join {a b c U W} : Arc D S a b U → Arc D S b c W → Arc D S a c (U + W)

variable {D : Drawing G} {S T : Set V} {a b c p q : V} {W : ℝ → ℝ → ℤ}

/-- Both endpoints lie in the allowed vertex set, including for an arc of length zero. -/
public theorem Arc.endpoints (h : Arc D S a b W) : a ∈ S ∧ b ∈ S := by
  induction h with
  | nil ha => exact ⟨ha, ha⟩
  | edge ha hb _ => exact ⟨ha, hb⟩
  | join _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- An arc inside `S` is also an arc inside every larger set. -/
public theorem Arc.mono (h : Arc D S a b W) (hst : S ⊆ T) : Arc D T a b W := by
  induction h with
  | nil ha => exact .nil (hst ha)
  | edge ha hb he => exact .edge (hst ha) (hst hb) he
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

private theorem change_along (h : Arc D S a b W) (hpq : G.Adj p q) (hout : q ∉ S)
    {s t : ℝ} (hst : s ≤ t) (hs : Span D p q s) (ht : Span D p q t)
    (miss : p ∈ S → ¬(s ≤ D.x p ∧ D.x p ≤ t)) :
    W t (D.height p q t) - W s (D.height p q s) =
      cut D p q s t a - cut D p q s t b := by
  induction h with
  | nil => simp
  | @edge x y hx hy hxy =>
    apply edge_diff D hxy.ne hst
    intro z hl hr hz he
    have sub : ({x, y} : Set V) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have ne : ({x, y} : Set V) ≠ {p, q} := by
      intro eq
      rw [eq] at sub
      exact hout (sub (by simp))
    obtain ⟨v, hv, hv', rfl⟩ := shared_of_equal D hpq hxy ne.symm
      ⟨hs.1.trans hl, hr.trans ht.2⟩ hz he
    rcases hv with rfl | rfl
    · exact miss (sub hv') ⟨hl, hr⟩
    · exact hout (sub hv')
  | join _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply]
    omega

private theorem closed_constant (h : Arc D S a a W) (hpq : G.Adj p q) (hout : q ∉ S)
    {s t : ℝ} (hs : Span D p q s) (ht : Span D p q t)
    (miss : p ∈ S → ¬(min s t ≤ D.x p ∧ D.x p ≤ max s t)) :
    W s (D.height p q s) = W t (D.height p q t) := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst] at miss
    exact (sub_eq_zero.mp ((change_along h hpq hout hst hs ht miss).trans (sub_self _))).symm
  · rw [min_eq_right hts, max_eq_left hts] at miss
    exact sub_eq_zero.mp ((change_along h hpq hout hts ht hs miss).trans (sub_self _))

/-- If `q` lies outside the allowed set of a closed arc and is adjacent to `p`, the arc's
ray count at a near point on `pq` equals its count at `q`, even when `p` lies on the arc. -/
public theorem Arc.to_far_end (h : Arc D S a a W) (hpq : G.Adj p q) (hout : q ∉ S)
    {t : ℝ} (ht : Near D p q t) :
    W t (D.height p q t) = W (D.x q) (D.y q) := by
  rw [← D.height_right hpq.ne]
  refine closed_constant h hpq hout ht.span ⟨min_le_right .., le_max_right ..⟩ ?_
  intro _
  rcases ht.1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [min_eq_left hr.le]
    exact fun h => hl.not_ge h.1
  · rw [max_eq_left hl.le]
    exact fun h => hr.not_ge h.2

/-- A closed arc's vertical ray counts agree at the ends of any arc confined
to vertices outside its allowed set. -/
public theorem Arc.across (h : Arc D S a a W) {U : ℝ → ℝ → ℤ} (g : Arc D T b c U)
    (dis : ∀ v ∈ T, v ∉ S) : W (D.x b) (D.y b) = W (D.x c) (D.y c) := by
  induction g with
  | nil => rfl
  | @edge x y hx hy hxy =>
    have he := closed_constant h hxy (dis _ hy)
      (s := D.x x) (t := D.x y) ⟨min_le_left .., le_max_left ..⟩
      ⟨min_le_right .., le_max_right ..⟩ (fun hm => (dis _ hx hm).elim)
    simpa only [D.height_left, D.height_right hxy.ne] using he
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If `p` lies outside the allowed set, an arc's ray count at `p` agrees with its
count at any near abscissa on an incident edge `pq`. No condition on `q` is needed. -/
public theorem Arc.at_near (h : Arc D S a b W) (hpq : G.Adj p q) (hout : p ∉ S)
    {t : ℝ} (ht : Near D p q t) :
    W t (D.height p q t) = W (D.x p) (D.y p) := by
  have ends := h.endpoints
  have miss (v : V) (hv : v ∈ S) :
      ¬(min (D.x p) t ≤ D.x v ∧ D.x v ≤ max (D.x p) t) := by
    rcases lt_or_gt_of_ne (D.xinj.ne (show p ≠ v from fun e => hout (e ▸ hv))) with h' | h'
    · exact fun hm => (max_lt h' (ht.2.1 v h')).not_ge hm.2
    · exact fun hm => (lt_min h' (ht.2.2 v h')).not_ge hm.1
  have hz (v : V) (hv : v ∈ S) : cut D q p (min (D.x p) t) (max (D.x p) t) v = 0 := by
    have hn : ¬(min (D.x p) t < D.x v ∧ D.x v ≤ max (D.x p) t ∧
        D.height q p (D.x v) < D.y v) := fun hm => miss v hv ⟨hm.1.le, hm.2.1⟩
    simp only [cut, tick, hn, ite_false]
  have hx : Span D q p (D.x p) := ⟨min_le_right .., le_max_right ..⟩
  have hy := (span_comm D p q t).mp ht.span
  have he := change_along h hpq.symm hout
    (min_le_max : min (D.x p) t ≤ max (D.x p) t)
    ⟨le_min hx.1 hy.1, (min_le_left ..).trans hx.2⟩
    ⟨hx.1.trans (le_max_left ..), max_le hx.2 hy.2⟩ (miss q)
  rw [hz a ends.1, hz b ends.2, sub_self, sub_eq_zero] at he
  rw [D.height_symm hpq.ne]
  rcases le_total (D.x p) t with hpt | htp
  · simpa only [min_eq_left hpt, max_eq_right hpt, D.height_right hpq.ne.symm] using he
  · simpa only [min_eq_right htp, max_eq_left htp, D.height_right hpq.ne.symm] using he.symm

end MetaMathlibExt.FiveColor.HamiltonianBook
