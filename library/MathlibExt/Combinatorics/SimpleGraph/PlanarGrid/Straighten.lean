/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Transitions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Noncrossing after a change of coordinates

Consider two framed placements of a finite graph, the first saturated
and the second in general position with all original vertices surrounded
by their neighbors. On a nonvertical line avoiding vertices, each cut edge other
than a leftmost edge has a strictly earlier cut edge across a common
triangle. The absence of folds makes this assignment injective.
A prefix count rules out ties, even when many edges are concurrent.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology

open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn
open Finset
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm)

section Order

/-- If every element of a finite type except one has a strictly smaller
predecessor for a real score, and the assigned predecessors are distinct
away from the exception, the scores are all distinct. -/
theorem distinct_scores {E : Type*} [Finite E] (x : E → ℝ) (prev : E → E) (first : E)
    (grow : ∀ b, b ≠ first → x (prev b) < x b)
    (unique : ∀ a b, a ≠ first → b ≠ first → prev a = prev b → a = b) :
    Function.Injective x := by
  classical
  let := Fintype.ofFinite E
  intro a b eq
  by_contra ne
  let s := univ.filter fun e => x e ≤ x b
  have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _, eq.le⟩
  have hb : b ∈ s.erase a := mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  have low : s.card ≤ (s.erase first).card + 1 := by
    by_cases h : first ∈ s
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have inj : (s.erase first).card ≤ ((s.erase a).erase b).card := by
    refine card_le_card_of_injOn prev ?_ ?_
    · intro i hi
      obtain ⟨n, hin⟩ := mem_erase.mp hi
      have l := lt_of_lt_of_le (grow i n) (mem_filter.mp hin).2
      exact mem_erase.mpr ⟨fun h => (lt_irrefl _) (h ▸ l),
        mem_erase.mpr ⟨fun h => (ne_of_lt l) (by rw [h, eq]), mem_filter.mpr ⟨mem_univ _, l.le⟩⟩⟩
    exact fun u hu v hv e => unique u v (mem_erase.mp hu).1 (mem_erase.mp hv).1 e
  have h1 := Finset.card_lt_card (erase_ssubset ha)
  have h2 := Finset.card_lt_card (erase_ssubset hb)
  omega

end Order

variable {V : Type*} {G : SimpleGraph V} {p q : V → Point} {a b c d : V}

/-- A consecutive sector starting with the given base edge, in either
orientation of that edge. -/
def Face (p : V → Point) (G : SimpleGraph V) (a b c : V) : Prop :=
  Sector p G a b c ∨ Sector p G b a c

/-- Reversing the base does not affect face incidence. -/
theorem Face.symm (h : Face p G a b c) : Face p G b a c := Or.symm h

/-- In a finite saturated drawing, a face incident to one edge is
also incident to the next edge in cyclic order. -/
theorem Face.next [Finite V] (h : Face p G a b c) (hs : Saturated p G) :
    Face p G b c a :=
  h.elim (fun f => .inl (f.rotate hs)) (fun f => .inr ((f.rotate hs).rotate hs))

/-- The base of an incident triangle is an edge. -/
theorem Face.adj (h : Face p G a b c) : G.Adj a b :=
  h.elim (fun f => f.fst) (fun f => f.fst.symm)

section Sides

variable [Finite V] {G : SimpleGraph (WithFrame V)} {p q : WithFrame V → Point}
  {a b c d : WithFrame V}

/-- Every open side of the line through a directed edge containing a vertex
in the new placement contains a third vertex of an incident triangle.
For a fixed edge at most one such third vertex lies on a given side.
Incidence uses the first placement and sides use the second. -/
structure TwoSides (p q : V → Point) (G : SimpleGraph V) : Prop where
  /-- A positive side containing any vertex has an incident triangle there. -/
  exists_left : ∀ ⦃a b x⦄, G.Adj a b → 0 < turn (q a) (q b) (q x) →
    ∃ c, Face p G a b c ∧ 0 < turn (q a) (q b) (q c)
  /-- Two incident triangles with the same base on the same positive side coincide. -/
  unique : ∀ ⦃a b c d⦄, Face p G a b c → Face p G a b d →
    0 < turn (q a) (q b) (q c) → 0 < turn (q a) (q b) (q d) → c = d

private theorem both (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v))
    (v : V) (ha : G.Adj (.inl v) b) :
    ∃ c d, Face p G (.inl v) b c ∧ Face p G (.inl v) b d ∧
      0 < turn (q (.inl v)) (q b) (q c) ∧ turn (q (.inl v)) (q b) (q d) < 0 ∧
      ∀ x, Face p G (.inl v) b x → x = c ∨ x = d := by
  obtain ⟨⟨c, e, hc⟩, ⟨d, f, hd⟩⟩ := (hp.surround h v).incident h ha
  have all (x) (i : Face p G (.inl v) b x) : x = c ∨ x = d :=
    i.imp (hc x) (fun k => hd x (k.rotate h))
  have m : Face p G (.inl v) b c := .inl e
  have n : Face p G (.inl v) b d := .inr ((f.rotate h).rotate h)
  rcases mul_neg_iff.mp (hp.opposite h hq hg hs e f) with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨c, d, m, n, i, j, all⟩
  exact ⟨d, c, n, m, j, i, fun x k => (all x k).symm⟩

private theorem corner_face (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (i j : Fin 3) (ha : G.Adj (.inr i) (.inr j))
    (hx : 0 < turn (q (.inr i)) (q (.inr j)) (q a)) :
    ∃! c, Face p G (.inr i) (.inr j) c ∧ 0 < turn (q (.inr i)) (q (.inr j)) (q c) := by
  have d : i ≠ j := fun e => ha.ne (congrArg _ e)
  have eq : j = i+1 := by
    by_contra ne
    have e : i = j+1 := by revert d ne; fin_cases i <;> fin_cases j <;> decide
    have k := hq.left_side e a (by rintro rfl; simp [turn, mul_comm] at hx)
      (by rintro rfl; simp [turn] at hx)
    rw [turn_rot, turn_swap, neg_pos] at k
    exact k.not_ge hx.le
  subst j
  obtain ⟨⟨b, hb, hne⟩, rev⟩ := hp.boundary h i
  refine ⟨b, ⟨.inl hb, hq.left_side rfl b hb.snd.ne (hb.close h).ne⟩, ?_⟩
  rintro x ⟨e | e, _⟩
  · exact hne x e
  exact (rev ⟨_, e⟩).elim

/-- For two finite framed placements with the first saturated and the second
in general position with every original vertex surrounded, the second has
an incident face on each occupied side of an edge and at most one per side. -/
theorem Framed.twoSides (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v)) : TwoSides p q G := by
  have aux {a b x} (ha : G.Adj a b) (hx : 0 < turn (q a) (q b) (q x)) :
      ∃! c, Face p G a b c ∧ 0 < turn (q a) (q b) (q c) := by
    rcases a with v | i
    · obtain ⟨c, d, m, _, k, l, all⟩ := both hp h hq hg hs v ha
      refine ⟨c, ⟨m, k⟩, fun y hy => (all y hy.1).resolve_right fun e => ?_⟩
      exact l.not_ge (e ▸ hy.2.le)
    rcases b with v | j
    · obtain ⟨c, d, _, m, k, l, all⟩ := both hp h hq hg hs v ha.symm
      refine ⟨d, ⟨m.symm, ?_⟩, fun y hy => (all y hy.1.symm).resolve_left fun e => ?_⟩
      · rwa [turn_rot, turn_swap, neg_pos]
      have hk := hy.2
      rw [e, turn_rot, turn_swap, neg_pos] at hk
      exact hk.not_ge k.le
    exact corner_face hp h hq i j ha hx
  exact ⟨fun _ _ _ ha hx => (aux ha hx).exists,
    fun _ _ _ _ m n hx hy => (aux m.adj hx).unique ⟨m, hx⟩ ⟨n, hy⟩⟩

end Sides

/-- Height relative to the line through `o` of slope `s`. -/
def offset (o : Point) (s : ℝ) (z : Point) := det2 (1,s) (z - o)

/-- Ordered edges strictly cut by the line, directed from below to above. -/
abbrev Cut (q : V → Point) (G : SimpleGraph V) (o : Point) (s : ℝ) :=
  {e : V × V // G.Adj e.1 e.2 ∧ offset o s (q e.1) < 0 ∧ 0 < offset o s (q e.2)}

variable {o : Point} {s : ℝ}

namespace Cut

/-- Horizontal coordinate of the intersection with the cutting line. -/
def atLine (e : Cut q G o s) : ℝ :=
  o.1 + turn (q e.val.1) (q e.val.2) o /
    (offset o s (q e.val.2) - offset o s (q e.val.1))

private theorem turn_at (e : Cut q G o s) {z : Point} (hz : offset o s z = 0) :
    turn (q e.val.1) (q e.val.2) z = (atLine e - z.1) *
      (offset o s (q e.val.2) - offset o s (q e.val.1)) := by
  have ep := sub_pos.mpr (e.property.2.1.trans e.property.2.2)
  rw [atLine, sub_mul, add_mul, div_mul_cancel₀ _ ep.ne']
  simp [turn, offset, det2] at hz ⊢
  linear_combination ((q e.val.2).1 - (q e.val.1).1) * hz

/-- If a point on the line belongs to a cut edge, its first coordinate
is the intersection coordinate. -/
theorem atLine_eq (e : Cut q G o s) {z : Point} (hz : offset o s z = 0)
    (he : z ∈ Segment (q e.val.1) (q e.val.2)) : atLine e = z.1 := by
  have ep := sub_pos.mpr (e.property.2.1.trans e.property.2.2)
  have ht := turn_zero he
  rw [turn_at e hz] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right ep.ne')

private theorem line_hit (e : Cut q G o s) :
    ∃ t ∈ Ioo (0 : ℝ) 1, offset o s (mix (q e.val.1) (q e.val.2) t) = 0 := by
  let a := q e.val.1
  let b := q e.val.2
  let u := offset o s a
  let v := offset o s b
  have ha : u < 0 := e.property.2.1
  have hb : 0 < v := e.property.2.2
  have hp := sub_pos.mpr (ha.trans hb)
  let t := -u / (v - u)
  have eq : offset o s (mix a b t) = u + t * (v - u) := by
    simp [u, v, offset, det2, mix, ray]
    ring
  refine ⟨t, ⟨div_pos (neg_pos.mpr ha) hp, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
  rw [eq, show t * (v-u) = -u from div_mul_cancel₀ _ hp.ne', add_neg_cancel]

private theorem step_lt {e f : Cut q G o s} (h : 0 < turn (q e.val.1) (q e.val.2) (q c))
    (eq : f.val = (e.val.1, c) ∨ f.val = (c, e.val.2)) : atLine f < atLine e := by
  obtain ⟨t, ht, hz⟩ := line_hit f
  rw [atLine_eq f hz (segment_iff.mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩), ← sub_pos]
  apply pos_of_mul_pos_left _ (sub_pos.mpr (e.property.2.1.trans e.property.2.2)).le
  rw [← turn_at e hz, turn_mix]
  rcases eq with eq | eq
  · rw [eq]
    simpa [turn] using (show 0 < t * turn (q e.val.1) (q e.val.2) (q c) from mul_pos ht.1 h)
  rw [eq]
  have he : turn (q e.val.1) (q e.val.2) (q e.val.2) = 0 := by simp [turn, mul_comm]
  simp only [he, mul_zero, add_zero]
  exact mul_pos (sub_pos.mpr ht.2) h

end Cut

namespace Cut

private theorem occupied (hg : General q) (e f : Cut q G o s) (ne : e ≠ f)
    (hle : atLine f ≤ atLine e) : ∃ x, 0 < turn (q e.val.1) (q e.val.2) (q x) := by
  by_contra! hn
  obtain ⟨t, ht, hz⟩ := line_hit f
  have he := atLine_eq f hz (segment_iff.mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  rw [he] at hle
  have h : 0 ≤ turn (q e.val.1) (q e.val.2) (mix (q f.val.1) (q f.val.2) t) := by
    rw [turn_at e hz]
    exact mul_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr (e.property.2.1.trans e.property.2.2)).le
  rw [turn_mix] at h
  have a := hn f.val.1
  have b := hn f.val.2
  have k := sub_pos.mpr ht.2
  have ha := mul_nonpos_of_nonneg_of_nonpos k.le a
  have hb := mul_nonpos_of_nonneg_of_nonpos ht.1.le b
  have eq (x) (hh : 0 ≤ turn (q e.val.1) (q e.val.2) (q x)) :
      x = e.val.1 ∨ x = e.val.2 := by
    by_contra! he
    exact (hg.pos e.property.1.ne he.1.symm he.2.symm) ((hn x).antisymm hh)
  have i := eq f.val.1 (nonneg_of_mul_nonneg_right (by linarith only [h, hb]) k)
  have j := eq f.val.2 (nonneg_of_mul_nonneg_right (by linarith only [h, ha]) ht.1)
  have i' := i.resolve_right fun h => by
    have l := f.property.2.1
    rw [h] at l
    exact l.not_ge e.property.2.2.le
  have j' := j.resolve_left fun h => by
    have l := f.property.2.2
    rw [h] at l
    exact l.not_ge e.property.2.1.le
  exact ne (Subtype.ext (Prod.ext i' j')).symm

private def Step (p : V → Point) (e f : Cut q G o s) : Prop :=
  ∃ c, Face p G e.val.1 e.val.2 c ∧ 0 < turn (q e.val.1) (q e.val.2) (q c) ∧
    (f.val = (e.val.1, c) ∨ f.val = (c, e.val.2))

private theorem step_exists [Finite V] (h : TwoSides p q G) (hp : Saturated p G)
    (hg : General q) (hn : ∀ a, offset o s (q a) ≠ 0)
    (e f : Cut q G o s) (ne : e ≠ f) (hle : atLine f ≤ atLine e) :
    ∃ g, Step p e g := by
  obtain ⟨x, hx⟩ := occupied hg e f ne hle
  obtain ⟨c, hc, l⟩ := h.exists_left e.property.1 hx
  rcases (hn c).lt_or_gt with t | t
  · exact ⟨⟨(c, e.val.2), (hc.next hp).adj.symm, t, e.property.2.2⟩, c, hc, l, .inr rfl⟩
  exact ⟨⟨(e.val.1, c), (hc.symm.next hp).adj, e.property.2.1, t⟩, c, hc, l, .inl rfl⟩

private theorem reverse_step [Finite V] (hp : Saturated p G)
    {e f : Cut q G o s} (h : Step p e f) :
    ∃ a, Face p G f.val.2 f.val.1 a ∧ 0 < turn (q f.val.2) (q f.val.1) (q a) ∧
      (e.val = (f.val.1, a) ∨ e.val = (a, f.val.2)) := by
  obtain ⟨c, hc, ht, eq | eq⟩ := h
  · rw [eq]
    exact ⟨e.val.2, (hc.next hp).next hp, by rw [turn_rot]; exact ht, .inl rfl⟩
  rw [eq]
  exact ⟨e.val.1, hc.next hp, by rw [← turn_rot]; exact ht, .inr rfl⟩

private theorem step_unique [Finite V] (hp : Saturated p G) (h : TwoSides p q G)
    {e f g : Cut q G o s} (i : Step p e g) (j : Step p f g) : e = f := by
  obtain ⟨a, ha, la, ea⟩ := reverse_step hp i
  obtain ⟨b, hb, lb, eb⟩ := reverse_step hp j
  have he := h.unique ha hb la lb
  subst b
  have k := e.property.2
  have l := f.property.2
  rcases ea with ea | ea <;> rcases eb with eb | eb
  · exact Subtype.ext (ea.trans eb.symm)
  · rw [ea] at k
    rw [eb] at l
    exact (lt_asymm k.2 l.1).elim
  · rw [ea] at k
    rw [eb] at l
    exact (lt_asymm k.1 l.2).elim
  exact Subtype.ext (ea.trans eb.symm)

end Cut

/-- In a finite saturated drawing, suppose the second placement is in
general position and has the occupied-side incidence and uniqueness
properties of `TwoSides`. The cut edges have distinct intersections with
any nonvertical line avoiding all vertices. -/
theorem Cut.injective [Finite V] (h : TwoSides p q G) (hp : Saturated p G)
    (hg : General q) (hn : ∀ a, offset o s (q a) ≠ 0) :
    Function.Injective (atLine (q := q) (G := G) (o := o) (s := s)) := by
  classical
  let := Fintype.ofFinite (Cut q G o s)
  intro e f eq
  obtain ⟨u, _, hu⟩ := univ.exists_min_image atLine ⟨e, mem_univ _⟩
  have choose (i : Cut q G o s) : ∃ j, i ≠ u → Step p i j := by
    by_cases he : i = u
    · exact ⟨u, fun hi => (hi he).elim⟩
    obtain ⟨j, hj⟩ := step_exists h hp hg hn i u he (hu i (mem_univ _))
    exact ⟨j, fun _ => hj⟩
  choose prev hprev using choose
  refine distinct_scores atLine prev u ?_ ?_ eq
  · intro i hi
    obtain ⟨c, _, ht, hk⟩ := hprev i hi
    exact step_lt ht hk
  intro i j hi hj e
  have k := hprev i hi
  rw [e] at k
  exact step_unique hp h k (hprev j hj)

private theorem cut_through (hn : ∀ a, offset o s (q a) ≠ 0)
    (h : G.Adj a b) (hz : o ∈ Segment (q a) (q b)) :
    ∃ e : Cut q G o s, e.atLine = o.1 ∧ (e.val = (a,b) ∨ e.val = (b,a)) := by
  have eq : offset o s o = 0 := by simp [offset, det2]
  have both : ¬ (0 < offset o s (q a) ∧ 0 < offset o s (q b)) ∧
      ¬ (offset o s (q a) < 0 ∧ offset o s (q b) < 0) := by
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := segment_iff.mp hz
    have e : (1 - t) * offset o s (q a) + t * offset o s (q b) = 0 := by
      calc
        _ = offset o s (mix (q a) (q b) t) := by simp [offset, det2, mix, ray]; ring
        _ = 0 := by rw [← he, eq]
    rcases ht.eq_or_lt with h0 | h0
    · simp [← h0, hn] at e
    constructor
    · exact fun k => e.not_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht') k.1.le) (mul_pos h0 k.2))
    exact fun k => e.not_lt (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') k.1.le) (mul_neg_of_pos_of_neg h0 k.2))
  rcases (hn a).lt_or_gt with ha | ha <;> rcases (hn b).lt_or_gt with hb | hb
  · exact (both.2 ⟨ha, hb⟩).elim
  · exact ⟨⟨(a,b), h, ha, hb⟩, Cut.atLine_eq _ eq hz, .inl rfl⟩
  · exact ⟨⟨(b,a), h.symm, hb, ha⟩, Cut.atLine_eq _ eq ((segment_comm _ _).subset hz), .inr rfl⟩
  exact (both.1 ⟨ha, hb⟩).elim

/-- On a finite saturated drawing the incidence conditions of `TwoSides`
ensure the second placement is crossing-free if it is in general position. -/
theorem TwoSides.clear [Finite V] (h : TwoSides p q G) (hp : Saturated p G)
    (hg : General q) : Clear q G := by
  refine Separate.clear ?_ hg
  intro a b c d ab cd ac ad bc bd z i j
  have hz (x) : q x - z ≠ 0 := by
    intro e
    rw [sub_eq_zero] at e
    subst z
    rcases hg.endpoint ab.ne i with rfl | rfl
    · exact (hg.endpoint cd.ne j).elim ac ad
    exact (hg.endpoint cd.ne j).elim bc bd
  obtain ⟨s, hn⟩ := avoiding _ hz
  obtain ⟨e, he, u⟩ := cut_through (s := s) hn ab i
  obtain ⟨f, hf, w⟩ := cut_through (s := s) hn cd j
  have eq := Cut.injective h hp hg hn (he.trans hf.symm)
  subst f
  rcases u with u | u <;> rcases w with w | w <;> grind

/-- The second of two finite framed placements satisfies the closed-segment
condition when the first is saturated and the second is in general position
with all original vertices surrounded by their neighbors. -/
theorem Framed.straighten [Finite V] {G : SimpleGraph (WithFrame V)}
    {p q : WithFrame V → Point} (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v)) : Clear q G :=
  (hp.twoSides h hq hg hs).clear h hg

end SimpleGraph.PlanarGrid
