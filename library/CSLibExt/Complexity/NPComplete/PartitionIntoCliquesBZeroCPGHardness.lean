/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatNPComplete
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to PARTITION INTO CLIQUES on B₀-CPG graphs

The reduction goes through PLANAR MONOTONE RECTILINEAR 3SAT, whose instances carry a drawing: the
variables are intervals of a horizontal axis, the positive clauses are horizontal bars above it,
the negative ones bars below it, and vertical legs join the bars to the intervals. The reduction
replaces the drawing by a list of horizontal and vertical grid segments and takes their contact
graph. The segments are of two kinds.

* *Movable* segments, no two of which touch: a vertical *post* across the axis for each variable,
  and one spare post; for each leg, a vertical *drop* from its bar and a horizontal *wire* in the
  row next to the axis.
* *Fixed* segments: a *bar* for each clause; for each leg, a vertical *link* from the drop to the
  wire, and a horizontal *gap* from the wire back to the previous leg or post on that side.

The clique bound is the number of movable segments.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (pairs mem_pairs pairs_nodup)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-! ### Contact graphs -/

/-- Two grid points, read as the lower and upper corner of a box. -/
private abbrev Seg := (ℕ × ℕ) × (ℕ × ℕ)

/-- For two boxes whose corners are in order: they have a common grid point. -/
private def Meets (s t : Seg) : Prop := s.1 ≤ t.2 ∧ t.1 ≤ s.2

private instance instDecidableMeets (s t : Seg) : Decidable (Meets s t) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem meets_iff {s t : Seg} (hs : s.1 ≤ s.2) (ht : t.1 ≤ t.2) :
    Meets s t ↔ (Set.Icc s.1 s.2 ∩ Set.Icc t.1 t.2).Nonempty := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  exact ⟨fun h => ⟨⟨hs, h.1⟩, h.2, ht⟩, fun h => ⟨h.1.2, h.2.1⟩⟩

/-- The contact graph of a list of segments, with clique bound `K`. -/
private abbrev contact (S : List Seg) (K : ℕ) : PartitionIntoCliquesInstance :=
  (S.length, (pairs S.length).filter fun e => decide (Meets (S.getD e.1 0) (S.getD e.2 0)), K)

private theorem contact_adj {S : List Seg} {K : ℕ} {u v : Fin S.length} :
    (Graph (contact S K)).Adj u v ↔ u ≠ v ∧ Meets S[u] S[v] := by
  have mem (a b : Fin S.length) :
      (a.val, b.val) ∈ (contact S K).2.1 ↔ a.val < b.val ∧ Meets S[a] S[b] := by
    simp [mem_pairs]
  change (u ≠ v ∧ ((u.val, v.val) ∈ _ ∨ (v.val, u.val) ∈ _)) ↔ _
  rw [mem, mem]
  refine and_congr_right fun h => ?_
  rcases lt_or_gt_of_ne (fun e => h (Fin.ext e) : u.val ≠ v.val) with h | h <;>
    simp [h, h.not_gt, Meets, and_comm]

private theorem contact_wellFormed {S : List Seg} {K : ℕ}
    (hS : ∀ s ∈ S, s.1 < s.2 ∧ (s.1.1 = s.2.1 ∨ s.1.2 = s.2.2))
    (hP : S.Pairwise fun s t => interiorPoints s ∩ interiorPoints t = ∅)
    (h₀ : 0 < K) (hK : K ≤ S.length) : WellFormed (contact S K) := by
  have hs (v : Fin S.length) := hS S[v] (List.getElem_mem _)
  have mem {e : ℕ × ℕ} (he : e ∈ (contact S K).2.1) := mem_pairs.1 (List.mem_of_mem_filter he)
  refine ⟨⟨⟨(pairs_nodup _).filter _, fun e he => ?_⟩, h₀, hK⟩, fun v => S[v], hs,
    fun u v h => ?_, fun u v h => ?_⟩
  · exact ⟨(mem he).1.trans (mem he).2, (mem he).2, (mem he).1.ne,
      fun h => (mem he).1.not_gt (mem h).1⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact List.pairwise_iff_getElem.1 hP u v u.isLt v.isLt h
    · rw [Set.inter_comm]
      exact List.pairwise_iff_getElem.1 hP v u v.isLt u.isLt h
  · rw [contact_adj, and_iff_right h]
    exact meets_iff (hs u).1.le (hs v).1.le

/-- If every segment contains one of the points `Q`, then the contact graph has a partition into
at most `Q.length` cliques. -/
private theorem feasible_of_points {S : List Seg} (Q : List (ℕ × ℕ))
    (h : ∀ s ∈ S, ∃ q ∈ Q, s.1 ≤ q ∧ q ≤ s.2) :
    PartitionIntoCliquesFeasible (contact S Q.length) := by
  have key (v : Fin S.length) : ∃ j : Fin Q.length, S[v].1 ≤ Q[j] ∧ Q[j] ≤ S[v].2 := by
    obtain ⟨_, hq, hs⟩ := h _ (List.getElem_mem v.isLt)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
    exact ⟨⟨j, hj⟩, hs⟩
  choose c hc using key
  refine ⟨_, le_rfl, c, fun j u hu v hv hne => contact_adj.2 ⟨hne, ?_⟩⟩
  have hu : c u = j := hu
  have hv : c v = j := hv
  have h₁ := hc u
  have h₂ := hc v
  rw [hu] at h₁
  rw [hv] at h₂
  exact ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩

/-- Suppose that no two segments of `M` meet and that the contact graph of `M ++ F` has a partition
into at most `M.length` cliques. Then every segment of `F` meets its owner, a segment of `M`, and
segments of `F` with the same owner meet. -/
private theorem owner_of_feasible {M F : List Seg} (hM : M.Pairwise fun s t => ¬ Meets s t)
    (hs : ∀ s ∈ M ++ F, s.1 ≤ s.2)
    (h : PartitionIntoCliquesFeasible (contact (M ++ F) M.length)) :
    ∃ own : Seg → Seg, ∀ f ∈ F, own f ∈ M ∧ Meets (own f) f ∧
      ∀ g ∈ F, own g = own f → Meets g f := by
  classical
  obtain ⟨k, hk, c, hc⟩ := h
  have same {u v : Fin (M ++ F).length} (e : c u = c v) : Meets (M ++ F)[u] (M ++ F)[v] := by
    by_cases h : u = v
    · subst h
      exact ⟨hs _ (List.getElem_mem _), hs _ (List.getElem_mem _)⟩
    · exact (contact_adj.1 (hc (c v) e rfl h)).2
  let i (a : Fin M.length) : Fin (M ++ F).length := ⟨a, a.isLt.trans_le (by simp)⟩
  have hi (a : Fin M.length) : (M ++ F)[i a] = M[a] := List.getElem_append_left a.isLt
  have apart {a b : Fin M.length} (e : Meets M[a] M[b]) : a = b := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact List.pairwise_iff_getElem.1 hM a b a.isLt b.isLt h e
    · exact List.pairwise_iff_getElem.1 hM b a b.isLt a.isLt h e.symm
  have inj : Function.Injective (c ∘ i) := fun a b e => apart (by simpa only [hi] using same e)
  have surj := (inj.bijective_of_nat_card_le (by simpa using hk)).surjective
  have key (f : Seg) (hf : f ∈ F) : ∃ a : Fin M.length, ∃ b : Fin (M ++ F).length,
      (M ++ F)[b] = f ∧ c (i a) = c b := by
    obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 (List.mem_append_right M hf)
    obtain ⟨a, ha⟩ := surj (c ⟨b, hb⟩)
    exact ⟨a, ⟨b, hb⟩, e, ha⟩
  choose a b hb e using key
  refine ⟨fun f => if h : f ∈ F then M[a f h] else f, fun f hf => ?_⟩
  simp only [hf, ↓reduceDIte]
  refine ⟨List.getElem_mem _, by simpa only [hi, hb] using same (e f hf), fun g hg h => ?_⟩
  simp only [hg, ↓reduceDIte] at h
  have hag : a g hg = a f hf := apart (by
    rw [h]
    exact ⟨hs _ (List.mem_append_left _ (List.getElem_mem _)),
      hs _ (List.mem_append_left _ (List.getElem_mem _))⟩)
  have := same ((e g hg).symm.trans (hag ▸ e f hf))
  rwa [hb, hb] at this

/-! ### Boxes on the two sides of the axis -/

/-- For a horizontal or vertical segment `s`: the point `(x, y)` of the doubled grid lies on `s` and
is not one of its ends. -/
private def Inside (s : Seg) (x y : ℕ) : Prop :=
  (2 * s.1.1 ≤ x ∧ x ≤ 2 * s.2.1 ∧ 2 * s.1.2 ≤ y ∧ y ≤ 2 * s.2.2) ∧
  (s.1.1 = s.2.1 → 2 * s.1.2 < y ∧ y < 2 * s.2.2) ∧
  (s.1.2 = s.2.2 → 2 * s.1.1 < x ∧ x < 2 * s.2.1)

/-- For horizontal or vertical segments: they have no common interior point. -/
private def Apart (s t : Seg) : Prop := ∀ x y, Inside s x y → ¬ Inside t x y

private theorem Apart.interior {s t : Seg} (h : Apart s t) :
    interiorPoints s ∩ interiorPoints t = ∅ := by
  have inside {s : Seg} {x y : ℕ} (hz : (x, y) ∈ interiorPoints s) : Inside s x y := by
    simp only [interiorPoints, double, Set.mem_sdiff, Set.mem_Icc, Prod.mk_le_mk,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hz
    unfold Inside
    omega
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ ⟨hs, ht⟩
  exact h x y (inside hs) (inside ht)

private theorem Apart.of_not_meets {s t : Seg} (h : ¬ Meets s t) : Apart s t := by
  intro x y hs ht
  simp only [Meets, Prod.le_def] at h
  have := hs.1
  have := ht.1
  omega

section Sides

variable (z : ℕ)

/-- The height at distance `n` from the axis on the side `a`: `true` is above, `false` below. -/
private def level (a : Bool) (n : ℕ) : ℕ := if a then z + n else z - n

/-- The box `r`, given by positions and distances from the axis, on the side `a`. -/
private def place (a : Bool) (r : Seg) : Seg :=
  if a then ((r.1.1, z + r.1.2), (r.2.1, z + r.2.2)) else ((r.1.1, z - r.2.2), (r.2.1, z - r.1.2))

/-- The distances of the box `r` from the axis are ordered, positive and less than `z`. -/
private def Low (r : Seg) : Prop := 1 ≤ r.1.2 ∧ r.1.2 ≤ r.2.2 ∧ r.2.2 < z

/-- The vertical segment across the axis at the position `p`. -/
private def post (p : ℕ) : Seg := ((p, z - 1), (p, z + 1))

variable {z} {r t : Seg} {a b : Bool}

private theorem meets_place (hr : Low z r) (ht : Low z t) :
    Meets (place z a r) (place z b t) ↔ a = b ∧ Meets r t := by
  unfold Low at hr ht
  cases a <;> cases b <;> simp [place, Meets, Prod.le_def] <;> omega

private theorem apart_place (hr : Low z r) (ht : Low z t) (h : a = b → Apart r t) :
    Apart (place z a r) (place z b t) := by
  unfold Low at hr ht
  intro x y
  by_cases e : a = b
  · have := h e x (if a then y - 2 * z else 2 * z - y)
    subst e
    cases a <;> simp only [Inside, place, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
  · cases a <;> cases b <;>
      simp only [Inside, place, Bool.false_eq_true, ↓reduceIte, not_true] at e ⊢ <;> omega

private theorem meets_post (hr : Low z r) {p : ℕ} :
    Meets (post z p) (place z a r) ↔ r.1.1 ≤ p ∧ p ≤ r.2.1 ∧ r.1.2 = 1 := by
  unfold Low at hr
  cases a <;> simp [post, place, Meets, Prod.le_def] <;> omega

private theorem apart_post (hr : Low z r) {p : ℕ} : Apart (post z p) (place z a r) := by
  unfold Low at hr
  intro x y
  cases a <;>
    simp only [Inside, post, place, true_imp_iff, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem place_proper (hr : Low z r)
    (h : r.1.1 = r.2.1 ∧ r.1.2 < r.2.2 ∨ r.1.1 < r.2.1 ∧ r.1.2 = r.2.2) :
    (place z a r).1 < (place z a r).2 ∧
      ((place z a r).1.1 = (place z a r).2.1 ∨ (place z a r).1.2 = (place z a r).2.2) := by
  unfold Low at hr
  rw [Prod.lt_iff]
  cases a <;> simp only [place, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem mem_place (hr : Low z r) {x n : ℕ}
    (h : (r.1.1 ≤ x ∧ x ≤ r.2.1) ∧ r.1.2 ≤ n ∧ n ≤ r.2.2) :
    (place z a r).1 ≤ (x, level z a n) ∧ (x, level z a n) ≤ (place z a r).2 := by
  unfold Low at hr
  cases a <;> simp only [place, level, Prod.mk_le_mk, Bool.false_eq_true, ↓reduceIte] <;> omega

end Sides

/-! ### The layout -/

/-- The greatest entry of a list, or `0` if the list is empty. -/
private def top (l : List ℕ) : ℕ := l.max?.getD 0

private theorem top_spec {l : List ℕ} {x : ℕ} (h : x ∈ l) : top l ∈ l ∧ ∀ y ∈ l, y ≤ top l := by
  cases e : l.max? with
  | none => rw [List.max?_eq_none_iff.1 e] at h; cases h
  | some a => simpa [top, e] using List.max?_eq_some_iff.1 e

/-- The least entry of a list, or `0` if the list is empty. -/
private def bot (l : List ℕ) : ℕ := l.min?.getD 0

private theorem bot_spec {l : List ℕ} {x : ℕ} (h : x ∈ l) : bot l ∈ l ∧ ∀ y ∈ l, bot l ≤ y := by
  cases e : l.min? with
  | none => rw [List.min?_eq_none_iff.1 e] at h; cases h
  | some a => simpa [bot, e] using List.min?_eq_some_iff.1 e

/-- The greatest entry of `l` that is less than `x`, or `0` if there is none. -/
private def before (l : List ℕ) (x : ℕ) : ℕ := top (l.filter fun p => decide (p < x))

private theorem before_spec {l : List ℕ} {x p : ℕ} (hp : p ∈ l) (h : p < x) :
    before l x ∈ l ∧ before l x < x ∧ ∀ q ∈ l, q < x → q ≤ before l x := by
  have mem {q : ℕ} : q ∈ l.filter (fun p => decide (p < x)) ↔ q ∈ l ∧ q < x := by
    rw [List.mem_filter, decide_eq_true_eq]
  obtain ⟨h₁, h₂⟩ := top_spec (mem.2 ⟨hp, h⟩)
  exact ⟨(mem.1 h₁).1, (mem.1 h₁).2, fun q hq hx => h₂ q (mem.2 ⟨hq, hx⟩)⟩

/-- A leg: its side of the axis, its position, and the distance of its bar from the axis. -/
private abbrev Leg := Bool × ℕ × ℕ

/-- A bar: its side of the axis, its distance from the axis, its first and its last position. -/
private abbrev Bar := Bool × ℕ × ℕ × ℕ

section Layout

variable (z : ℕ) (P : List ℕ) (T : List Leg) (B : List Bar)

/-- The last position before the leg `l` among the posts and the legs on the side of `l`. -/
private def prev (l : Leg) : ℕ :=
  before (P ++ (T.filter fun m => decide (m.1 = l.1)).map fun m => m.2.1) l.2.1

-- A drop runs from the bar of its leg to distance `2` from the axis, and a link from there to
-- distance `1`. At that distance a wire and a gap run from the leg to the previous post or leg.
private def drop (l : Leg) : Seg := place z l.1 ((l.2.1, 2), (l.2.1, l.2.2))
private def link (l : Leg) : Seg := place z l.1 ((l.2.1, 1), (l.2.1, 2))
private def wire (l : Leg) : Seg := place z l.1 ((prev P T l + 1, 1), (l.2.1, 1))
private def gap (l : Leg) : Seg := place z l.1 ((prev P T l, 1), (prev P T l + 1, 1))
private def bar (b : Bar) : Seg := place z b.1 ((b.2.2.1, b.2.1), (b.2.2.2, b.2.1))

private def movable : List Seg := P.map (post z) ++ (T.map (drop z) ++ T.map (wire z P T))
private def fixed : List Seg := B.map (bar z) ++ (T.map (link z) ++ T.map (gap z P T))

/-- The contact graph of all segments, with the number of movable segments as clique bound. -/
private abbrev network : PartitionIntoCliquesInstance :=
  contact (movable z P T ++ fixed z P T B) (movable z P T).length

/-- The leg `l` reaches the bar `b`, which is on its side. -/
private def Touch (l : Leg) (b : Bar) : Prop :=
  l.1 = b.1 ∧ b.2.1 ≤ l.2.2 ∧ b.2.2.1 ≤ l.2.1 ∧ l.2.1 ≤ b.2.2.2

/-- Posts at the positions `P`, legs `T` and bars `B` around the axis at height `z`, without
crossings: a leg ends at every bar that it reaches, and bars at the same distance on one side are
disjoint. Positions modulo `3` tell posts from legs, and one post comes before all legs. -/
private structure Layout : Prop where
  posts : P.Nodup
  legs : T.Nodup
  bars : B.Nodup
  spare : ∃ p ∈ P, ∀ l ∈ T, p < l.2.1
  post_mod : ∀ p ∈ P, p % 3 = 0
  leg_mod : ∀ l ∈ T, l.2.1 % 3 = 2
  leg_height : ∀ l ∈ T, 3 ≤ l.2.2 ∧ l.2.2 < z
  bar_height : ∀ b ∈ B, 3 ≤ b.2.1 ∧ b.2.1 < z ∧ b.2.2.1 < b.2.2.2
  leg_inj : ∀ l ∈ T, ∀ m ∈ T, l.1 = m.1 → l.2.1 = m.2.1 → l = m
  bar_apart : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b.1 = c.1 → b.2.1 = c.2.1 →
    b.2.2.2 < c.2.2.1 ∨ c.2.2.2 < b.2.2.1
  touch_height : ∀ l ∈ T, ∀ b ∈ B, Touch l b → b.2.1 = l.2.2

variable {z P T B} {l m : Leg} {b : Bar}

private theorem Layout.prev_spec (L : Layout z P T B) (hl : l ∈ T) :
    prev P T l < l.2.1 ∧ (prev P T l ∈ P ∨ ∃ m ∈ T, m.1 = l.1 ∧ m.2.1 = prev P T l) ∧
    (∀ p ∈ P, p < l.2.1 → p ≤ prev P T l) ∧
    ∀ m ∈ T, m.1 = l.1 → m.2.1 < l.2.1 → m.2.1 ≤ prev P T l := by
  obtain ⟨p, hp, h⟩ := L.spare
  obtain ⟨h₁, h₂, h₃⟩ := before_spec
    (l := P ++ (T.filter fun m => decide (m.1 = l.1)).map fun m => m.2.1)
    (List.mem_append_left _ hp) (h l hl)
  refine ⟨h₂, (List.mem_append.1 h₁).imp id fun h => ?_, fun p hp => h₃ p
    (List.mem_append_left _ hp), fun m hm e => h₃ _ (List.mem_append_right _ (List.mem_map.2
      ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true e⟩, rfl⟩))⟩
  obtain ⟨m, hm, e⟩ := List.mem_map.1 h
  obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
  exact ⟨m, hm, of_decide_eq_true hs, e⟩

/-- Of two different legs on one side, the later one has its predecessor at or after the other. -/
private theorem Layout.order (L : Layout z P T B) (hl : l ∈ T) (hm : m ∈ T) (e : l.1 = m.1) :
    l = m ∨ l.2.1 ≤ prev P T m ∨ m.2.1 ≤ prev P T l := by
  rcases lt_trichotomy l.2.1 m.2.1 with h | h | h
  · exact .inr (.inl ((L.prev_spec hm).2.2.2 l hl e h))
  · exact .inl (L.leg_inj l hl m hm e h)
  · exact .inr (.inr ((L.prev_spec hl).2.2.2 m hm e.symm h))

private theorem Layout.prev_add_one_lt (L : Layout z P T B) (hl : l ∈ T) :
    prev P T l + 1 < l.2.1 := by
  have := L.leg_mod l hl
  obtain ⟨h, hp | ⟨m, hm, -, e⟩, -⟩ := L.prev_spec hl
  · have := L.post_mod _ hp; omega
  · have := L.leg_mod m hm; omega

private theorem Layout.low_drop (L : Layout z P T B) (hl : l ∈ T) :
    Low z ((l.2.1, 2), (l.2.1, l.2.2)) := by
  have := L.leg_height l hl; simp only [Low]; omega

private theorem Layout.low_wire (L : Layout z P T B) (hl : l ∈ T) :
    Low z ((prev P T l + 1, 1), (l.2.1, 1)) := by
  have := L.leg_height l hl; simp only [Low]; omega

private theorem Layout.low_bar (L : Layout z P T B) (hb : b ∈ B) :
    Low z ((b.2.2.1, b.2.1), (b.2.2.2, b.2.1)) := by
  have := L.bar_height b hb; simp only [Low]; omega

private theorem Layout.low_link (L : Layout z P T B) (hl : l ∈ T) :
    Low z ((l.2.1, 1), (l.2.1, 2)) := by
  have := L.leg_height l hl; simp only [Low]; omega

private theorem Layout.low_gap (L : Layout z P T B) (hl : l ∈ T) :
    Low z ((prev P T l, 1), (prev P T l + 1, 1)) := by
  have := L.leg_height l hl; simp only [Low]; omega

private theorem Layout.proper (L : Layout z P T B) : ∀ s ∈ movable z P T ++ fixed z P T B,
    s.1 < s.2 ∧ (s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) := by
  simp only [movable, fixed, List.forall_mem_append, List.forall_mem_map]
  refine ⟨⟨fun p _ => ⟨Prod.lt_iff.2 (.inr ⟨le_rfl, ?_⟩), .inl rfl⟩,
      fun l hl => place_proper (L.low_drop hl) (.inl ⟨rfl, (L.leg_height l hl).1⟩),
      fun l hl => place_proper (L.low_wire hl) (.inr ⟨L.prev_add_one_lt hl, rfl⟩)⟩,
    fun b hb => place_proper (L.low_bar hb) (.inr ⟨(L.bar_height b hb).2.2, rfl⟩),
    fun l hl => place_proper (L.low_link hl) (.inl ⟨rfl, Nat.one_lt_two⟩),
    fun l hl => place_proper (L.low_gap hl) (.inr ⟨Nat.lt_succ_self _, rfl⟩)⟩
  simp only [post]; omega

private theorem Layout.movable_apart (L : Layout z P T B) :
    (movable z P T).Pairwise fun s t => ¬ Meets s t := by
  simp only [movable, List.pairwise_append, List.pairwise_map, List.forall_mem_append,
    List.forall_mem_map]
  refine ⟨L.posts.pairwise_of_forall_ne fun p _ q _ h => ?_,
    ⟨L.legs.pairwise_of_forall_ne fun l hl m hm h => ?_,
      L.legs.pairwise_of_forall_ne fun l hl m hm h => ?_, fun l hl m hm => ?_⟩,
    fun p hp => ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
  · simp only [post, Meets, Prod.le_def]; omega
  · rw [drop, drop, meets_place (L.low_drop hl) (L.low_drop hm)]
    exact fun h' => h (L.leg_inj l hl m hm h'.1 (le_antisymm h'.2.1.1 h'.2.2.1))
  · rw [wire, wire, meets_place (L.low_wire hl) (L.low_wire hm)]
    rintro ⟨e, h₁, h₂⟩
    have := (L.order hl hm e).resolve_left h
    simp only [Prod.le_def] at h₁ h₂; omega
  · rw [drop, wire, meets_place (L.low_drop hl) (L.low_wire hm)]
    simp [Meets, Prod.le_def]
  · have := L.post_mod p hp
    have := L.leg_mod l hl
    rw [drop, meets_post (L.low_drop hl)]
    simp only; omega
  · have := L.post_mod p hp
    have := L.leg_mod l hl
    have := (L.prev_spec hl).2.2.1 p hp
    rw [wire, meets_post (L.low_wire hl)]
    simp only; omega

private theorem Layout.crossless (L : Layout z P T B) :
    (movable z P T ++ fixed z P T B).Pairwise fun s t =>
      interiorPoints s ∩ interiorPoints t = ∅ := by
  refine List.Pairwise.imp Apart.interior (List.pairwise_append.2
    ⟨L.movable_apart.imp Apart.of_not_meets, ?_, ?_⟩)
  · simp only [fixed, List.pairwise_append, List.pairwise_map, List.forall_mem_append,
      List.forall_mem_map]
    refine ⟨L.bars.pairwise_of_forall_ne fun b hb c hc h =>
        apart_place (L.low_bar hb) (L.low_bar hc) fun e => ?_,
      ⟨L.legs.pairwise_of_forall_ne fun l hl m hm h =>
          apart_place (L.low_link hl) (L.low_link hm) fun e => ?_,
        L.legs.pairwise_of_forall_ne fun l hl m hm h =>
          apart_place (L.low_gap hl) (L.low_gap hm) fun e => ?_,
        fun l hl m hm => apart_place (L.low_link hl) (L.low_gap hm) fun e => ?_⟩,
      fun b hb => ⟨fun l hl => apart_place (L.low_bar hb) (L.low_link hl) fun e => ?_,
        fun l hl => apart_place (L.low_bar hb) (L.low_gap hl) fun e => ?_⟩⟩ <;>
      intro x y <;> simp only [Inside, true_imp_iff]
    · have := L.bar_apart b hb c hc h e
      omega
    · have : l.2.1 ≠ m.2.1 := fun h' => h (L.leg_inj l hl m hm e h')
      omega
    · have := (L.order hl hm e).resolve_left h
      have := L.prev_add_one_lt hl
      have := L.prev_add_one_lt hm
      omega
    · omega
    all_goals have := L.bar_height b hb; omega
  · simp only [movable, fixed, List.forall_mem_append, List.forall_mem_map]
    refine ⟨fun p _ => ⟨fun b hb => apart_post (L.low_bar hb), fun l hl =>
        apart_post (L.low_link hl), fun l hl => apart_post (L.low_gap hl)⟩,
      fun l hl => ⟨fun b hb => apart_place (L.low_drop hl) (L.low_bar hb) fun e => ?_,
        fun m hm => apart_place (L.low_drop hl) (L.low_link hm) fun e => ?_,
        fun m hm => apart_place (L.low_drop hl) (L.low_gap hm) fun e => ?_⟩,
      fun l hl => ⟨fun b hb => apart_place (L.low_wire hl) (L.low_bar hb) fun e => ?_,
        fun m hm => apart_place (L.low_wire hl) (L.low_link hm) fun e => ?_,
        fun m hm => apart_place (L.low_wire hl) (L.low_gap hm) fun e => ?_⟩⟩ <;>
      intro x y <;> simp only [Inside, true_imp_iff]
    · have := L.touch_height l hl b hb
      simp only [Touch, e, true_and] at this
      omega
    · omega
    · omega
    · have := L.bar_height b hb
      omega
    · omega
    · have := L.prev_add_one_lt hl
      have := L.prev_add_one_lt hm
      rcases L.order hl hm e with rfl | h <;> omega

/-! ### Cliques and truth values -/

/-- The last post before a leg. -/
private abbrev root (P : List ℕ) (l : Leg) : ℕ := before P l.2.1

/-- Every bar is reached by a leg such that the truth value at the last post before the leg is the
side of the bar. -/
private def Satisfies (P : List ℕ) (T : List Leg) (B : List Bar) (v : ℕ → Bool) : Prop :=
  ∀ b ∈ B, ∃ l ∈ T, Touch l b ∧ v (root P l) = b.1

private theorem Layout.root_spec (L : Layout z P T B) (hl : l ∈ T) :
    root P l ∈ P ∧ (prev P T l ∈ P → root P l = prev P T l) ∧
      ∀ m ∈ T, m.2.1 = prev P T l → root P m = root P l := by
  obtain ⟨p, hp, h⟩ := L.spare
  have spec {l : Leg} (hl : l ∈ T) : root P l ∈ P ∧ root P l < l.2.1 ∧
      ∀ p ∈ P, p < l.2.1 → p ≤ root P l := before_spec hp (h l hl)
  obtain ⟨h₁, h₂, h₃⟩ := spec hl
  obtain ⟨h₄, -, h₅, -⟩ := L.prev_spec hl
  refine ⟨h₁, fun h => le_antisymm (h₅ _ h₁ h₂) (h₃ _ h h₄), fun m hm e => ?_⟩
  obtain ⟨h₆, h₇, h₈⟩ := spec hm
  refine le_antisymm (h₃ _ h₆ (by omega)) (h₈ _ h₁ ?_)
  have := h₅ _ h₁ h₂
  have := L.post_mod _ h₁
  have := L.leg_mod m hm
  omega

/-- The movable segments that can meet a bar, a link and a gap. -/
private theorem Layout.touches (L : Layout z P T B) {s : Seg} (hs : s ∈ movable z P T) :
    (∀ b ∈ B, Meets s (bar z b) → ∃ l ∈ T, s = drop z l ∧ Touch l b) ∧
    (∀ l ∈ T, Meets s (link z l) → s = drop z l ∨ s = wire z P T l) ∧
    ∀ l ∈ T, Meets s (gap z P T l) → s = post z (root P l) ∨ s = wire z P T l ∨
      ∃ m ∈ T, s = wire z P T m ∧ m.1 = l.1 ∧ m.2.1 = prev P T l := by
  simp only [movable, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨p, hp, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;>
    refine ⟨fun b hb h => ?_, fun l hl h => ?_, fun l hl h => ?_⟩
  · rw [bar, meets_post (L.low_bar hb)] at h
    have := L.bar_height b hb
    simp only at h; omega
  · rw [link, meets_post (L.low_link hl)] at h
    have := L.post_mod p hp
    have := L.leg_mod l hl
    simp only at h; omega
  · rw [gap, meets_post (L.low_gap hl)] at h
    have := L.prev_add_one_lt hl
    have := (L.prev_spec hl).2.2.1 p hp
    obtain rfl : p = prev P T l := by simp only at h; omega
    exact .inl (by rw [(L.root_spec hl).2.1 hp])
  · rw [bar, drop, meets_place (L.low_drop hm) (L.low_bar hb)] at h
    exact ⟨m, hm, rfl, h.1, h.2.2.2, h.2.2.1, h.2.1.1⟩
  · rw [link, drop, meets_place (L.low_drop hm) (L.low_link hl)] at h
    exact .inl (congrArg _ (L.leg_inj m hm l hl h.1 (le_antisymm h.2.1.1 h.2.2.1)))
  · rw [gap, drop, meets_place (L.low_drop hm) (L.low_gap hl)] at h
    simp [Meets, Prod.le_def] at h
  · rw [bar, wire, meets_place (L.low_wire hm) (L.low_bar hb)] at h
    have := L.bar_height b hb
    have := h.2.2.2
    simp only at this; omega
  · rw [link, wire, meets_place (L.low_wire hm) (L.low_link hl)] at h
    refine .inr (congrArg _ ((L.order hm hl h.1).resolve_right ?_))
    have h₁ := h.2.1.1
    have h₂ := h.2.2.1
    have := L.prev_add_one_lt hl
    simp only at h₁ h₂; omega
  · rw [gap, wire, meets_place (L.low_wire hm) (L.low_gap hl)] at h
    have h₁ := h.2.1.1
    have h₂ := h.2.2.1
    simp only at h₁ h₂
    rcases L.order hm hl h.1 with rfl | h' | h'
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨m, hm, rfl, h.1, le_antisymm h' h₂⟩)
    · have := L.prev_add_one_lt hl
      omega

/-- A partition of the contact graph within the clique bound gives truth values that satisfy all
bars. -/
private theorem Layout.sound (L : Layout z P T B)
    (h : PartitionIntoCliquesFeasible (network z P T B)) : ∃ v, Satisfies P T B v := by
  classical
  obtain ⟨own, hown⟩ := owner_of_feasible L.movable_apart (fun s hs => (L.proper s hs).1.le) h
  have inB {b} (hb : b ∈ B) : bar z b ∈ fixed z P T B :=
    List.mem_append_left _ (List.mem_map_of_mem hb)
  have inL {l} (hl : l ∈ T) : link z l ∈ fixed z P T B :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hl))
  have inG {l} (hl : l ∈ T) : gap z P T l ∈ fixed z P T B :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hl))
  -- If a wire does not own its gap, the last post before it owns a gap on the same side.
  have pull (n : ℕ) : ∀ l ∈ T, l.2.1 = n → own (gap z P T l) ≠ wire z P T l →
      ∃ m ∈ T, m.1 = l.1 ∧ own (gap z P T m) = post z (root P l) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro l hl rfl hne
      obtain ⟨hd, ht, hs⟩ := hown _ (inG hl)
      rcases (L.touches hd).2.2 l hl ht with e | e | ⟨m, hm, e, e₁, e₂⟩
      · exact ⟨l, hl, rfl, e⟩
      · exact absurd e hne
      · have hm' : own (gap z P T m) ≠ wire z P T m := fun h' => by
          have := hs _ (inG hm) (h'.trans e.symm)
          rw [gap, gap, meets_place (L.low_gap hm) (L.low_gap hl)] at this
          have h₁ : prev P T l ≤ prev P T m + 1 := this.2.2.1
          have := L.prev_add_one_lt hm
          omega
        have hlt := (L.prev_spec hl).1
        obtain ⟨k, hk, h₁, h₂⟩ := ih _ (e₂ ▸ hlt) m hm rfl hm'
        exact ⟨k, hk, h₁.trans e₁, by rw [h₂, (L.root_spec hl).2.2 m hm e₂]⟩
  -- A post has the value `true` if it owns a gap above the axis.
  refine ⟨fun p => decide (∃ m ∈ T, m.1 = true ∧ own (gap z P T m) = post z p), fun b hb => ?_⟩
  obtain ⟨hd, ht, hs⟩ := hown _ (inB hb)
  obtain ⟨l, hl, e, hlb⟩ := (L.touches hd).1 b hb ht
  refine ⟨l, hl, hlb, ?_⟩
  -- The drop of `l` owns the bar, so not the link; hence the wire does not own the gap.
  obtain ⟨hd', ht', hs'⟩ := hown _ (inL hl)
  have e' : own (link z l) = wire z P T l := by
    refine ((L.touches hd').2.1 l hl ht').resolve_left fun h' => ?_
    have := hs _ (inL hl) (h'.trans e.symm)
    rw [link, bar, meets_place (L.low_link hl) (L.low_bar hb)] at this
    have h₁ : b.2.1 ≤ 2 := this.2.2.2
    have := L.bar_height b hb
    omega
  obtain ⟨m, hm, h₁, h₂⟩ := pull _ l hl rfl fun h' => by
    have := hs' _ (inG hl) (h'.trans e'.symm)
    rw [gap, link, meets_place (L.low_gap hl) (L.low_link hl)] at this
    have h₁ : l.2.1 ≤ prev P T l + 1 := this.2.2.1
    have := L.prev_add_one_lt hl
    omega
  have hmb := h₁.trans hlb.1
  cases hb' : b.1 with
  | true => exact decide_eq_true ⟨m, hm, hmb.trans hb', h₂⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨k, hk, h₃, h₄⟩
    have := (hown _ (inG hm)).2.2 _ (inG hk) (h₄.trans h₂.symm)
    rw [gap, gap, meets_place (L.low_gap hk) (L.low_gap hm), h₃, hmb, hb'] at this
    exact Bool.false_ne_true this.1.symm

/-- Truth values that satisfy all bars give a partition of the contact graph within the clique
bound. -/
private theorem Layout.complete (L : Layout z P T B) {v : ℕ → Bool} (h : Satisfies P T B v) :
    PartitionIntoCliquesFeasible (network z P T B) := by
  -- One point of each movable segment, chosen by the truth values.
  let Q := P.map (fun p => (p, level z (v p) 1)) ++
    (T.map (fun l => (l.2.1, level z l.1 (if v (root P l) = l.1 then l.2.2 else 2))) ++
      T.map fun l => (if v (root P l) = l.1 then l.2.1 else prev P T l + 1, level z l.1 1))
  have hpost {p} (hp : p ∈ P) : (p, level z (v p) 1) ∈ Q :=
    List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hdrop {l} (hl : l ∈ T) :
      (l.2.1, level z l.1 (if v (root P l) = l.1 then l.2.2 else 2)) ∈ Q :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩))
  have hwire {l} (hl : l ∈ T) :
      (if v (root P l) = l.1 then l.2.1 else prev P T l + 1, level z l.1 1) ∈ Q :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩))
  rw [network, show (movable z P T).length = Q.length by simp [movable, Q]]
  refine feasible_of_points Q ?_
  simp only [movable, fixed, List.forall_mem_append, List.forall_mem_map]
  refine ⟨⟨fun p hp => ⟨_, hpost hp, ?_⟩,
      fun l hl => ⟨_, hdrop hl, mem_place (L.low_drop hl) ⟨⟨le_rfl, le_rfl⟩, ?_⟩⟩,
      fun l hl => ⟨_, hwire hl, mem_place (L.low_wire hl) ⟨?_, le_rfl, le_rfl⟩⟩⟩,
    fun b hb => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · cases v p <;> simp [post, level] <;> omega
  · have := L.leg_height l hl
    split_ifs <;> simp only <;> omega
  · have := L.prev_add_one_lt hl
    split_ifs <;> simp only <;> omega
  · obtain ⟨l, hl, ht, hv⟩ := h b hb
    refine ⟨_, hdrop hl, ?_⟩
    rw [ite_eq_left (hv.trans ht.1.symm), ← L.touch_height l hl b hb ht, bar, ← ht.1]
    exact mem_place (L.low_bar hb) ⟨ht.2.2, le_rfl, le_rfl⟩
  · by_cases hv : v (root P l) = l.1
    · exact ⟨_, hwire hl, mem_place (L.low_link hl) (by simp [hv])⟩
    · exact ⟨_, hdrop hl, mem_place (L.low_link hl) (by simp [hv])⟩
  · by_cases hv : v (root P l) = l.1
    · obtain ⟨-, h₁, h₂⟩ := L.root_spec hl
      rcases (L.prev_spec hl).2.1 with hp | ⟨m, hm, e₁, e₂⟩
      · refine ⟨_, hpost hp, ?_⟩
        rw [← h₁ hp, hv, h₁ hp]
        exact mem_place (L.low_gap hl) (by simp)
      · refine ⟨_, hwire hm, ?_⟩
        rw [h₂ m hm e₂, e₁, ite_eq_left hv, e₂]
        exact mem_place (L.low_gap hl) (by simp)
    · exact ⟨_, hwire hl, mem_place (L.low_gap hl) (by simp [hv])⟩

private theorem Layout.wellFormed (L : Layout z P T B) : WellFormed (network z P T B) := by
  refine contact_wellFormed L.proper L.crossless ?_ (by simp)
  obtain ⟨p, hp, -⟩ := L.spare
  exact List.length_pos_of_mem (List.mem_append_left _ (List.mem_map_of_mem hp))

end Layout

/-! ### The layout of a drawing -/

open PlanarMonotoneRectilinearThreeSat (PlanarMonotoneRectilinearThreeSatInstance clause side
  varInterval height leg PlanarMonotoneRectilinearThreeSatFeasible)

private abbrev Drawing := PlanarMonotoneRectilinearThreeSatInstance

/-- The positions of the legs of a clause. -/
private def feet (i : Drawing) (c : ℕ) : List ℕ := i.2.2.2.2.getD c []

-- Positions are scaled by `3`. The post of a variable stands just before its interval, and the
-- spare post, at the position `3`, before all of them.
private def axis (i : Drawing) : ℕ := top i.2.2.2.1 + 3

private def posts (i : Drawing) : List ℕ := (3 :: i.2.2.1.map fun v => 3 * v.1 + 6).dedup

private def legs (i : Drawing) : List Leg :=
  ((List.range i.2.1.length).flatMap fun c =>
    (feet i c).map fun x => (side i c, 3 * x + 8, height i c + 2)).dedup

private def bars (i : Drawing) : List Bar :=
  ((List.range i.2.1.length).map fun c =>
    (side i c, height i c + 2, 3 * bot (feet i c) + 8, 3 * top (feet i c) + 9)).dedup

/-- The drawing is well formed and has no empty clause. -/
private def Good (i : Drawing) : Prop :=
  (∀ C ∈ i.2.1, 0 < C.length) ∧ PlanarMonotoneRectilinearThreeSat.WellFormed i

variable {i : Drawing}

private theorem clause_mem {c : ℕ} (hc : c < i.2.1.length) : clause i c ∈ i.2.1 := by
  rw [clause, List.getD_eq_getElem _ _ hc]
  exact List.getElem_mem hc

private theorem Good.mem_feet (h : Good i) {c x : ℕ} :
    x ∈ feet i c ↔ ∃ j < (clause i c).length, leg i c j = x := by
  have e : (feet i c).length = (clause i c).length := by
    obtain ⟨-, -, -, -, -, hL, -⟩ := h
    have := congrArg (fun l => l.getD c 0) hL
    exact ((List.getD_map (d := []) ..).symm.trans this).trans (List.getD_map (d := []) ..)
  rw [← e, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (List.getD_eq_getElem _ _ hj).symm⟩

private theorem Good.span (h : Good i) {c : ℕ} (hc : c < i.2.1.length) :
    (∃ j < (clause i c).length, leg i c j = bot (feet i c)) ∧
    (∃ j < (clause i c).length, leg i c j = top (feet i c)) ∧
    ∀ j < (clause i c).length, bot (feet i c) ≤ leg i c j ∧ leg i c j ≤ top (feet i c) := by
  have hx := h.mem_feet.2 ⟨0, h.1 _ (clause_mem hc), rfl⟩
  refine ⟨h.mem_feet.1 (bot_spec hx).1, h.mem_feet.1 (top_spec hx).1, fun j hj => ?_⟩
  have hj := h.mem_feet.2 ⟨j, hj, rfl⟩
  exact ⟨(bot_spec hx).2 _ hj, (top_spec hx).2 _ hj⟩

private theorem Good.mem_legs (h : Good i) {l : Leg} : l ∈ legs i ↔ ∃ c < i.2.1.length,
    ∃ j < (clause i c).length, (side i c, 3 * leg i c j + 8, height i c + 2) = l := by
  simp only [legs, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_map, h.mem_feet]
  constructor
  · rintro ⟨c, hc, _, ⟨j, hj, rfl⟩, e⟩; exact ⟨c, hc, j, hj, e⟩
  · rintro ⟨c, hc, j, hj, e⟩; exact ⟨c, hc, _, ⟨j, hj, rfl⟩, e⟩

private theorem mem_bars {b : Bar} : b ∈ bars i ↔ ∃ c < i.2.1.length,
    (side i c, height i c + 2, 3 * bot (feet i c) + 8, 3 * top (feet i c) + 9) = b := by
  simp only [bars, List.mem_dedup, List.mem_map, List.mem_range]

/-- A leg reaches only the bar of its own clause. -/
private theorem Good.own_bar (h : Good i) {c d j : ℕ} (hc : c < i.2.1.length)
    (hd : d < i.2.1.length) (hj : j < (clause i c).length)
    (ht : Touch (side i c, 3 * leg i c j + 8, height i c + 2)
      (side i d, height i d + 2, 3 * bot (feet i d) + 8, 3 * top (feet i d) + 9)) : c = d := by
  by_contra hne
  obtain ⟨hs, h₁, h₂, h₃⟩ := ht
  obtain ⟨⟨k, hk, e⟩, ⟨m, hm, e'⟩, -⟩ := h.span hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcross⟩ := h
  simp only at h₁ h₂ h₃
  exact hcross c hc d hd hne hs (by omega) j hj k hk m hm (by omega)

private theorem Good.layout (h : Good i) : Layout (axis i) (posts i) (legs i) (bars i) := by
  obtain ⟨-, -, -, -, hH, -, -, -, hpos, -, hinj, -⟩ := id h
  have height_le {c : ℕ} (hc : c < i.2.1.length) :
      0 < height i c ∧ height i c ≤ top i.2.2.2.1 := by
    have hc : c < i.2.2.2.1.length := hH ▸ hc
    have hm : height i c ∈ i.2.2.2.1 := by
      rw [height, List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    exact ⟨hpos _ hm, (top_spec hm).2 _ hm⟩
  refine ⟨List.nodup_dedup _, List.nodup_dedup _, List.nodup_dedup _,
    ⟨3, by simp [posts], fun l hl => ?_⟩, fun p hp => ?_, fun l hl => ?_, fun l hl => ?_,
    fun b hb => ?_, fun l hl m hm e e' => ?_, fun b hb b' hb' hne e e' => ?_,
    fun l hl b hb ht => ?_⟩
  · obtain ⟨c, _, j, _, rfl⟩ := h.mem_legs.1 hl
    simp only; omega
  · simp only [posts, List.mem_dedup, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨v, -, rfl⟩ <;> omega
  · obtain ⟨c, _, j, _, rfl⟩ := h.mem_legs.1 hl
    simp only; omega
  · obtain ⟨c, hc, j, _, rfl⟩ := h.mem_legs.1 hl
    have := height_le hc
    simp only [axis]; omega
  · obtain ⟨c, hc, rfl⟩ := mem_bars.1 hb
    have := height_le hc
    obtain ⟨⟨j, hj, -⟩, -, hs⟩ := h.span hc
    have := hs j hj
    simp only [axis]; omega
  · obtain ⟨c, hc, j, hj, rfl⟩ := h.mem_legs.1 hl
    obtain ⟨d, hd, k, hk, rfl⟩ := h.mem_legs.1 hm
    by_contra hne
    refine hinj c hc d hd e j hj k hk (fun h' => hne ?_) (by simp only at e'; omega)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rfl
  · obtain ⟨c, hc, rfl⟩ := mem_bars.1 hb
    obtain ⟨d, hd, rfl⟩ := mem_bars.1 hb'
    simp only at e e' ⊢
    obtain ⟨⟨j, hj, ej⟩, -, hs⟩ := h.span hc
    obtain ⟨⟨k, hk, ek⟩, -, ht⟩ := h.span hd
    have := hs j hj
    have := ht k hk
    -- Otherwise the first leg of one bar would reach the other bar.
    by_contra hcon
    refine hne ?_
    rcases le_total (bot (feet i c)) (bot (feet i d)) with h' | h'
    · rw [h.own_bar hd hc hk ⟨e.symm, e'.le, by simp only; omega, by simp only; omega⟩]
    · rw [h.own_bar hc hd hj ⟨e, e'.ge, by simp only; omega, by simp only; omega⟩]
  · obtain ⟨c, hc, j, hj, rfl⟩ := h.mem_legs.1 hl
    obtain ⟨d, hd, rfl⟩ := mem_bars.1 hb
    rw [h.own_bar hc hd hj ht]

/-- The variable of a literal is in range, and its post is the last post before the literal's
leg. -/
private theorem Good.root_eq (h : Good i) {c j : ℕ} (hc : c < i.2.1.length)
    (hj : j < (clause i c).length) :
    ((clause i c).getD j (0, true)).1 < i.1 ∧
      root (posts i) (side i c, 3 * leg i c j + 8, height i c + 2) =
        3 * (varInterval i ((clause i c).getD j (0, true)).1).1 + 6 := by
  obtain ⟨-, h₂, -, hI, -, -, hle, hdis, -, hleg, -, -⟩ := h
  have hu : ((clause i c).getD j (0, true)).1 < i.1 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact (h₂ _ (clause_mem hc)).2.2 _ (List.getElem_mem hj)
  obtain ⟨h₄, h₅⟩ := hleg c hc j hj
  have mem {u : ℕ} (hu : u < i.1) : 3 * (varInterval i u).1 + 6 ∈ posts i := by
    refine List.mem_dedup.2 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, ?_, rfl⟩))
    rw [varInterval, List.getD_eq_getElem _ _ (hI ▸ hu)]
    exact List.getElem_mem _
  obtain ⟨h₆, h₇, h₈⟩ := before_spec (x := 3 * leg i c j + 8) (mem hu) (by omega)
  refine ⟨hu, le_antisymm ?_ (h₈ _ (mem hu) (by omega))⟩
  simp only [root]
  generalize before (posts i) (3 * leg i c j + 8) = q at h₆ h₇
  simp only [posts, List.mem_dedup, List.mem_cons, List.mem_map] at h₆
  rcases h₆ with rfl | ⟨v, hv, rfl⟩
  · omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    have hkn : k < i.1 := hI ▸ hk
    rw [show i.2.2.1[k] = varInterval i k from (List.getD_eq_getElem _ _ hk).symm] at h₇ ⊢
    have := hle k hkn
    by_cases hne : k = ((clause i c).getD j (0, true)).1
    · rw [← hne]
    · have := hdis k hkn _ hu hne
      omega

/-- Some truth values satisfy all bars exactly when the formula is satisfiable. -/
private theorem Good.feasible_iff (h : Good i) :
    (∃ v, Satisfies (posts i) (legs i) (bars i) v) ↔
      PlanarMonotoneRectilinearThreeSatFeasible i := by
  classical
  obtain ⟨hne, -, hsign, -, -, -, hle, hdis, -⟩ := id h
  have sign {c j : ℕ} (hc : c < i.2.1.length) (hj : j < (clause i c).length) :
      ((clause i c).getD j (0, true)).2 = side i c := by
    have h0 := hne _ (clause_mem hc)
    rw [side, List.headD_eq_getD, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h0]
    rcases hsign _ (clause_mem hc) with e | e <;>
      rw [e _ (List.getElem_mem hj), e _ (List.getElem_mem h0)]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(List.range i.1).map fun u => v (3 * (varInterval i u).1 + 6), by simp,
      fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hC
    obtain ⟨l, hl, ht, hs⟩ := hv _ (mem_bars.2 ⟨c, hc, rfl⟩)
    obtain ⟨d, hd, j, hj, rfl⟩ := h.mem_legs.1 hl
    obtain rfl := h.own_bar hd hc hj ht
    obtain ⟨hu, hr⟩ := h.root_eq hd hj
    refine ⟨(clause i d).getD j (0, true), ?_, ?_⟩
    · rw [← show clause i d = i.2.1[d] from List.getD_eq_getElem _ _ hd,
        List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    · simp only [Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map, List.getElem_range,
        ← hr, hs, sign hd hj]
  · rintro ⟨a, _, ha⟩
    refine ⟨fun p => decide (∃ u < i.1, 3 * (varInterval i u).1 + 6 = p ∧ a.getD u false = true),
      fun b hb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_bars.1 hb
    obtain ⟨l, hl, hs⟩ := ha _ (clause_mem hc)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨hu, hr⟩ := h.root_eq hc hj
    have hsg := sign hc hj
    rw [List.getD_eq_getElem _ _ hj] at hu hr hsg
    refine ⟨_, h.mem_legs.2 ⟨c, hc, j, hj, rfl⟩, ⟨rfl, le_rfl, ?_⟩, ?_⟩
    · have := (h.span hc).2.2 j hj
      simp only; omega
    · rw [hr, ← hsg, ← show a.getD _ false = _ from hs, Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨w, hw, e, ht⟩ => ?_, fun ht => ⟨_, hu, rfl, ht⟩⟩
      by_cases hwj : w = (clause i c)[j].1
      · rwa [← hwj]
      · have := hdis w hw _ hu hwj
        have := hle w hw
        have := hle _ hu
        omega

/-! ### Polynomial time -/

section Encoding

open Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem raw_foldl (op : ℕ → ℕ → ℕ) (h : ∀ a b, op a b = a ∨ op a b = b)
    (hop : PolyRaw fun q : ℕ × ℕ => op q.1 q.2) :
    PolyRaw fun l : List ℕ => l.foldl op (l.headD 0) := by
  refine PolyRaw.foldl_delimit (c := fun l : List ℕ => l.headD 0) (l := fun l => l)
    (f := fun p => op p.2.1 p.2.2) (by fun_prop) .id (PolyRaw.snd.comp hop) fun _ s x => ?_
  rcases h s x with e | e <;> simp only [e] <;> omega

private theorem raw_top : PolyRaw top := by
  refine (raw_foldl max max_choice ?_).congr fun l => ?_
  · exact (PolyRaw.ite (PolyRaw.le .fst .snd) .snd .fst).congr fun q => by
      simp only [decide_eq_true_eq, max_def]
  · cases l with
    | nil => rfl
    | cons a l => simp only [top, List.max?_cons', Option.getD_some, List.headD_cons,
        List.foldl_cons, max_self]

private theorem raw_bot : PolyRaw bot := by
  refine (raw_foldl min min_choice ?_).congr fun l => ?_
  · exact (PolyRaw.ite (PolyRaw.le .fst .snd) .fst .snd).congr fun q => by
      simp only [decide_eq_true_eq, min_def]
  · cases l with
    | nil => rfl
    | cons a l => simp only [bot, List.min?_cons', Option.getD_some, List.headD_cons,
        List.foldl_cons, min_self]

section Tests

variable {f g : α → ℕ} {l : α → List β}

private theorem raw_le [∀ a, Decidable (f a ≤ g a)] (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := (PolyRaw.le hf hg).congr fun _ => by simp

private theorem raw_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    [∀ a, Decidable (p a ∧ q a)] (hp : PolyRaw fun a => decide (p a))
    (hq : PolyRaw fun a => decide (q a)) : PolyRaw fun a => decide (p a ∧ q a) :=
  (PolyRaw.and_comp hp hq).congr fun _ => by simp

private theorem raw_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    [∀ a, Decidable (p a ∨ q a)] (hp : PolyRaw fun a => decide (p a))
    (hq : PolyRaw fun a => decide (q a)) : PolyRaw fun a => decide (p a ∨ q a) :=
  (PolyRaw.or_comp hp hq).congr fun _ => by simp

private theorem raw_not {p : α → Prop} [DecidablePred p] [∀ a, Decidable (¬ p a)]
    (hp : PolyRaw fun a => decide (p a)) : PolyRaw fun a => decide (¬ p a) :=
  (PolyRaw.not_comp hp).congr fun _ => by simp

private theorem raw_imp {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    [∀ a, Decidable (p a → q a)] (hp : PolyRaw fun a => decide (p a))
    (hq : PolyRaw fun a => decide (q a)) : PolyRaw fun a => decide (p a → q a) :=
  (PolyRaw.or_comp (PolyRaw.not_comp hp) hq).congr fun _ => by simp [imp_iff_not_or]

private theorem raw_forall_mem {p : α → β → Prop} [∀ a, DecidablePred (p a)]
    [∀ a, Decidable (∀ x ∈ l a, p a x)] (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => decide (p q.1 q.2)) :
    PolyRaw fun a => decide (∀ x ∈ l a, p a x) :=
  (PolyRaw.all_comp (p := fun a x => decide (p a x)) hl hp).congr fun _ => by
    rw [Bool.eq_iff_iff]; simp

private theorem raw_forall_lt {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)]
    [∀ a, Decidable (∀ j < (l a).length, p a j)] (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × ℕ => decide (p q.1 q.2)) :
    PolyRaw fun a => decide (∀ j < (l a).length, p a j) :=
  (PolyRaw.all_comp (p := fun a x => decide (p a x)) (PolyRaw.range_length_comp hl) hp).congr
    fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem raw_nodup [∀ a, Decidable (l a).Nodup] (hl : PolyRaw l) :
    PolyRaw fun a => decide (l a).Nodup := by
  classical
  exact (PolyRaw.decide_eq (PolyRaw.dedup_comp hl) hl).congr fun _ => by simp [List.dedup_eq_self]

end Tests

attribute [local fun_prop] raw_top raw_bot raw_le raw_and raw_or raw_not raw_imp raw_forall_mem
  raw_forall_lt raw_nodup

section Reads

variable {i : α → Drawing} {c j : α → ℕ}

private theorem raw_clause (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun a => clause (i a) (c a) := by unfold clause; fun_prop

private theorem raw_feet (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun a => feet (i a) (c a) := by unfold feet; fun_prop

private theorem raw_height (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun a => height (i a) (c a) := by unfold height; fun_prop

private theorem raw_varInterval (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun a => varInterval (i a) (c a) := by unfold varInterval; fun_prop

private theorem raw_leg (hi : PolyRaw i) (hc : PolyRaw c) (hj : PolyRaw j) :
    PolyRaw fun a => leg (i a) (c a) (j a) := by unfold leg; fun_prop

attribute [local fun_prop] raw_clause in
private theorem raw_side (hi : PolyRaw i) (hc : PolyRaw c) :
    PolyRaw fun a => side (i a) (c a) := by unfold side; fun_prop

end Reads

attribute [local fun_prop] raw_clause raw_feet raw_height raw_varInterval raw_leg raw_side

open Classical in
private theorem raw_good : PolyRaw fun i : Drawing => decide (Good i) := by
  -- The number of variables is binary: compare it with the number of intervals first.
  have h : PolyRaw fun i : Drawing =>
      decide (i.2.2.1.length = i.1 ∧ Good (i.2.2.1.length, i.2)) := by
    unfold Good PlanarMonotoneRectilinearThreeSat.WellFormed
      PlanarMonotoneRectilinearThreeSat.IsMonotoneRectilinearRepresentation
    simp only [ne_eq, Prod.mk.injEq]
    fun_prop
  have e {i : Drawing} (h : i.2.2.1.length = i.1) : (i.2.2.1.length, i.2) = i := by rw [h]
  exact h.congr fun i => decide_eq_decide.2
    ⟨fun h => e h.1 ▸ h.2, fun h => ⟨h.2.2.2.1, (e h.2.2.2.1).symm ▸ h⟩⟩

private theorem raw_before : PolyRaw fun q : List ℕ × ℕ => before q.1 q.2 := by
  unfold before; fun_prop

attribute [local fun_prop] raw_before

private theorem raw_prev {P : α → List ℕ} {T : α → List Leg} {l : α → Leg} (hP : PolyRaw P)
    (hT : PolyRaw T) (hl : PolyRaw l) : PolyRaw fun a => prev (P a) (T a) (l a) := by
  unfold prev
  exact (PolyRaw.pair (by fun_prop) (by fun_prop)).comp raw_before

private theorem raw_place {z : α → ℕ} {s : α → Bool} {r : α → Seg} (hz : PolyRaw z)
    (hs : PolyRaw s) (hr : PolyRaw r) : PolyRaw fun a => place (z a) (s a) (r a) := by
  unfold place; fun_prop

private theorem raw_contact {S : α → List Seg} {K : α → ℕ} (hS : PolyRaw S) (hK : PolyRaw K) :
    PolyRaw fun a => contact (S a) (K a) := by
  have := PolyRaw.reverse (β := ℕ)
  unfold contact pairs Meets
  simp only [Prod.le_def]
  fun_prop

private theorem raw_axis : PolyRaw axis := by unfold axis; fun_prop
private theorem raw_posts : PolyRaw posts := by unfold posts; fun_prop
private theorem raw_legs : PolyRaw legs := by unfold legs; fun_prop
private theorem raw_bars : PolyRaw bars := by unfold bars; fun_prop

attribute [local fun_prop] raw_prev raw_place raw_axis raw_posts raw_legs raw_bars

private theorem raw_movable : PolyRaw fun i => movable (axis i) (posts i) (legs i) := by
  unfold movable post drop wire; fun_prop

private theorem raw_fixed : PolyRaw fun i => fixed (axis i) (posts i) (legs i) (bars i) := by
  unfold fixed bar link gap; fun_prop

open Classical in
/-- The instance built from a drawing, or a malformed instance if the drawing is not good. -/
private noncomputable def reduce (i : Drawing) : PartitionIntoCliquesInstance :=
  if Good i then network (axis i) (posts i) (legs i) (bars i) else (0, [], 0)

private theorem raw_reduce : PolyRaw reduce := by
  classical
  exact PolyRaw.ite_comp raw_good (raw_contact (raw_movable.append raw_fixed)
    raw_movable.length_comp) (.const _)

private theorem reduce_correct (i : Drawing) :
    WellFormed (reduce i) ∧ PartitionIntoCliquesFeasible (reduce i) ↔
      PlanarMonotoneRectilinearThreeSat.WellFormed i ∧
        PlanarMonotoneRectilinearThreeSatFeasible i := by
  by_cases h : Good i
  · rw [reduce, ite_eq_left h, and_iff_right h.layout.wellFormed, and_iff_right h.2,
      ← h.feasible_iff]
    exact ⟨h.layout.sound, fun ⟨_, hv⟩ => h.layout.complete hv⟩
  · rw [reduce, ite_eq_right h]
    refine ⟨fun h' => absurd h'.1.1.2.1 (lt_irrefl 0), fun ⟨hw, a, _, ha⟩ => ?_⟩
    refine absurd ⟨fun C hC => ?_, hw⟩ h
    obtain ⟨l, hl, _⟩ := ha C hC
    exact List.length_pos_of_mem hl

end Encoding

open Cslib.Complexity.PolynomialEncoding FrameLoop in
private theorem rectilinear_reduction : Cslib.Complexity.PolyManyOneRed
    PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec
    partitionIntoCliquesBZeroCPGDec := by
  have hc : PolyCanonical Drawing := by
    repeat' first
      | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
      | exact polyCanonical_bool
  have hd : PolyDecodable Drawing := by
    repeat' first
      | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
      | exact polyDecodable_bool
  refine ⟨fun x => bitEncode ((bitDecode (α := Drawing) x).elim (0, [], 0) reduce),
    (PolyRaw.decodeElim hc hd raw_reduce _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [partitionIntoCliquesBZeroCPGDec, bitDecode_bitEncode, decide_eq_true_eq,
    PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec]
  cases bitDecode (α := Drawing) x with
  | none => simp [WellFormed, PartitionIntoCliques.WellFormed]
  | some i => simpa using (reduce_correct i).symm

/-- **SAT reduces to PARTITION INTO CLIQUES on `B₀-CPG` graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Champseix, Galby, Munaro and Ries (2021), Theorem 11;
Deniz, Galby, Munaro and Ries (2018) (the class); Garey and Johnson (1979), [GT15]. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesBZeroCPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesBZeroCPGDec :=
  (PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans rectilinear_reduction

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
