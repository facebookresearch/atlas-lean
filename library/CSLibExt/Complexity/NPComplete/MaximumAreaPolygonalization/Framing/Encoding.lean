/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Amounts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Enumeration and well-formedness of the encoded points
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open Boundary
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

local notation "V" => ℝ × ℝ

/-- On a board satisfying the scale estimates, a real vertex identifies
both its pin and its choice of twin. -/
theorem vertex_inj (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    Function.Injective (fun z : Pin d s × Bool => z.1.vertex z.2) := by
  rintro ⟨a, u⟩ ⟨c, v⟩ e
  change a.vertex u = c.vertex v at e
  have hac : a = c := by
    by_contra hne
    apply pair_ne h he hne u v
    rw [← e]
    simp only [turn_eq, term]
    ring
  subst c
  by_cases huv : u = v
  · subst v; rfl
  obtain ⟨j, _, hj, _⟩ := facing h a
  obtain ⟨p, hp⟩ := has_port d.bound (s j)
  have hn : a ≠ (⟨j, p, hp⟩ : Pin d s) := fun h' => hj (congrArg Pin.site h')
  exfalso
  apply pair_ne h he hn u false
  rw [Bool.not_eq_iff.mpr huv, e]
  simp only [turn_eq, term]
  ring

private def block (d : Drawing) (s : ι → Site) (i : ι) :=
  (points d.bound (s i)).map Tiles.pt

private theorem mem_block {i : ι} {x : V} :
    x ∈ block d s i ↔ ∃ a : Pin d s, a.site = i ∧ ∃ u, a.vertex u = x := by
  simp only [block, points, List.map_flatMap, List.mem_flatMap, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact ⟨⟨i, p, hp⟩, rfl, false, rfl⟩
    · exact ⟨⟨i, p, hp⟩, rfl, true, rfl⟩
  · rintro ⟨⟨j, p, hp⟩, rfl, u, rfl⟩
    cases u
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩

private theorem blocks (h : Board d s adj r) {l : List ι}
    (hl : l.map s = d.start :: d.rest) :
    Anchors.B :: (0, (rise d : ℝ)) :: ordinary d = l.flatMap (block d s) := by
  have eq := congrArg (fun xs => (xs.flatMap (points d.bound)).map Tiles.pt) hl
  simp only [List.flatMap_map, List.map_flatMap, List.flatMap_cons, List.map_append,
    start_points h] at eq
  rw [ordinary, List.map_flatMap]
  exact eq.symm

/-- On a board, the small points including the base are exactly the
vertices of the pins. -/
theorem mem_small (h : Board d s adj r) {x : V} :
    x ∈ Anchors.B :: (0, (rise d : ℝ)) :: ordinary d ↔
      ∃ (a : Pin d s) (u : Bool), a.vertex u = x := by
  obtain ⟨l, _, hall, hl⟩ := h.enumeration
  rw [blocks h hl, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hi⟩
    obtain ⟨a, _, hu⟩ := mem_block.mp hi
    exact ⟨a, hu⟩
  · rintro ⟨a, u, rfl⟩
    exact ⟨a.site, hall _, mem_block.mpr ⟨a, rfl, u, rfl⟩⟩

private theorem nodup_block (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (i : ι) :
    (block d s i).Nodup := by
  simp only [block, points, List.map_flatMap, List.map_cons, List.map_nil]
  apply List.nodup_flatMap.mpr
  constructor
  · intro p hp
    let a : Pin d s := ⟨i, p, hp⟩
    have hn : a.vertex false ≠ a.vertex true :=
      (vertex_inj h he).ne (show (a, false) ≠ (a, true) by simp)
    exact List.nodup_cons.mpr ⟨fun e => hn (List.mem_singleton.mp e), List.nodup_singleton _⟩
  · apply ((slots d.bound (s i)).of_map _).pairwise_of_forall_ne
    intro p hp q hq hpq
    let a : Pin d s := ⟨i, p, hp⟩
    let c : Pin d s := ⟨i, q, hq⟩
    have aux (u v : Bool) : a.vertex u ≠ c.vertex v := by
      apply (vertex_inj h he).ne (a₁ := (a, u)) (a₂ := (c, v))
      exact fun e => hpq (congrArg (fun z => z.1.port) e)
    apply List.disjoint_left.mpr
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with he' | he'
    · exact aux false false he'
    · exact aux false true he'
    · exact aux true false he'
    · exact aux true true he'

private theorem small_nodup (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    (Anchors.B :: (0, (rise d : ℝ)) :: ordinary d).Nodup := by
  obtain ⟨l, hl, _, hs⟩ := h.enumeration
  rw [blocks h hs]
  refine List.nodup_flatMap.mpr ⟨fun i _ => nodup_block h he i, hl.imp ?_⟩
  intro i j hij
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, rfl, u, rfl⟩ := mem_block.mp hx
  obtain ⟨c, rfl, v, hv⟩ := mem_block.mp hy
  have eq : (c, v) = (a, u) := vertex_inj h he hv
  exact hij (congrArg (fun z => z.1.site) eq.symm)

private theorem ordinary_inside (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (x : V) (hx : x ∈ ordinary d) : (anchors h he).Inside x := by
  obtain ⟨a, u, rfl⟩ := (mem_small h).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  apply inside h he
  intro ha
  obtain ⟨hf, ht⟩ := base_ends h ha
  obtain ⟨hb, hu⟩ := List.nodup_cons.mp (small_nodup h he)
  cases u
  · rw [hf] at hx
    exact hb (List.mem_cons_of_mem _ hx)
  · rw [ht] at hx
    exact (List.nodup_cons.mp hu).1 hx

private theorem sizes (b : ℕ) (l : List Site) :
    2 * l.length ≤ (l.flatMap (points b)).length ∧
    (l.flatMap (points b)).length ≤ 6 * l.length ∧
    (l.flatMap (points b)).length % 2 = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ht : (points b x).length = 2 ∨ (points b x).length = 4 ∨ (points b x).length = 6 := by
      cases ho : x.other <;> simp [points, ports, ho]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- On a board the ordinary points form a nonempty list of even length. -/
theorem ordinary_size (h : Board d s adj r) :
    ordinary d ≠ [] ∧ (ordinary d).length % 2 = 0 := by
  obtain ⟨j, hj, _⟩ := attachment h
  obtain ⟨l, _, hall, hs⟩ := h.enumeration
  have hm : s j ∈ d.start :: d.rest := hs ▸ List.mem_map_of_mem (f := s) (hall j)
  have hm' : s j ∈ d.rest := (List.mem_cons.mp hm).resolve_left fun e =>
    hj (h.different (congrArg Site.pos (e.trans h.start.symm)))
  have hl := List.length_pos_of_mem hm'
  obtain ⟨ha, _, hb⟩ := sizes d.bound d.rest
  rw [← List.length_pos_iff, ordinary, List.length_map]
  exact ⟨by omega, hb⟩

private theorem room_bound {n k t : ℤ} {a b : ℕ} (hn : 1000 ≤ n) (hk : k ≤ 6 * n)
    (ht : t < n ^ 799) (ha : a + 702 + 1 < b) (hb : 799 < b) :
    k * (2 * n ^ a * n ^ 702) + t < n ^ b := by
  have hp : 0 < n := by omega
  have hu := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2 * n ^ a * n ^ 702 by positivity)
  have he : 6 * n * (2 * n ^ a * n ^ 702) = 12 * n ^ (a + 702 + 1) := by
    rw [pow_succ, pow_add]
    ring
  rw [he] at hu
  have h₁ := GapEstimates.step hn ha
  have h₂ := GapEstimates.step hn hb
  have h₃ : 0 < n ^ b := by positivity
  omega

private theorem room (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    (anchors h he).Room (ordinary d).length (budget d : ℝ) := by
  have hn := GapEstimates.scale_ge h.large
  have hc := count_le h
  have hs : (ordinary d).length ≤ 6 * d.rest.length := by
    rw [ordinary, List.length_map]
    exact (sizes d.bound d.rest).2.1
  obtain ⟨ht, hb⟩ := budget_bounds h
  have hu := room_bound hn (show ((ordinary d).length : ℤ) + 4 ≤ 6 * scale d.bound by omega)
    hb (a := 1700) (b := 3400) (by decide) (by decide)
  have hv := room_bound hn (show ((ordinary d).length : ℤ) + 1 ≤ 6 * scale d.bound by omega)
    hb (a := 702) (b := 1700) (by decide) (by decide)
  have heq : scale d.bound ^ 3400 = (scale d.bound ^ 1700) ^ 2 := pow_mul _ 1700 2
  rw [heq] at hu
  have hm := le_mul_of_one_le_right (show 0 ≤ scale d.bound ^ 1700 by positivity)
    (rise_bounds h he).1
  unfold Anchors.Room
  simp only [anchors, far]
  refine ⟨by exact_mod_cast ht, ?_, ?_⟩
  · exact_mod_cast hu.trans_le (le_mul_of_one_le_left (by positivity) (by decide : (1 : ℤ) ≤ 2))
  · exact_mod_cast hv.trans_le hm

private theorem decoded (d : Drawing) :
    List.ofFn (MinimumAreaPolygonalization.point (instanceOf d)) = (vertices d).map Tiles.pt := by
  have hh : List.ofFn (MinimumAreaPolygonalization.coord (instanceOf d)) = vertices d := by
    let decode := fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((q.1.1 : ℤ) - q.1.2, (q.2.1 : ℤ) - q.2.2)
    change List.ofFn (decode ∘ (instanceOf d).1.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [instanceOf, List.map_map, Function.comp_def, decode, parts]
  rw [← hh, List.map_ofFn]
  rfl

private theorem decoded_target (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    2 * (QuadraticProgramming.ratVal (instanceOf d).2 : ℝ) =
      (anchors h he).target (budget d : ℝ) := by
  have parts_cast (z : ℤ) : ((parts z).1 : ℝ) - (parts z).2 = (z : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg z
  simp only [QuadraticProgramming.ratVal, instanceOf, Rat.cast_div, Rat.cast_sub,
    Rat.cast_natCast, parts_cast, Anchors.target, anchors]
  push_cast
  ring

private theorem distinct_far {g : Anchors} {l : List (V)}
    (hl : (Anchors.B :: g.A :: l).Nodup) (hi : ∀ x ∈ l, g.Inside x) :
    (g.P :: g.Q :: g.A :: Anchors.B :: l).Nodup := by
  have hm := g.pos.trans (g.near.trans_lt g.far)
  have hx (x : V) (h : x ∈ g.A :: Anchors.B :: l) : x.1 < g.M := by
    rcases List.mem_cons.mp h with rfl | h
    · exact hm
    rcases List.mem_cons.mp h with rfl | h
    · exact hm
    exact ((le_abs_self _).trans (hi _ h).1).trans_lt g.far
  have hq : g.Q ∉ g.A :: Anchors.B :: l := fun h => (lt_irrefl g.M) (hx _ h)
  have hp : g.P ∉ g.A :: Anchors.B :: l := fun h => (lt_irrefl g.M) (hx _ h)
  have hpq : g.P ≠ g.Q := by
    intro e
    have : -g.M = g.M := congrArg Prod.snd e
    linarith
  exact List.nodup_cons.mpr ⟨fun h => hp ((List.mem_cons.mp h).resolve_left hpq),
    List.nodup_cons.mpr ⟨hq, (List.Perm.swap _ _ _).nodup hl⟩⟩

/-- On a board with the scale estimates, decoding the integer vertices and
area threshold gives a well-formed frame for the prescribed anchors,
ordinary points, and budget. -/
theorem encoded_frame (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    Frame (instanceOf d) (anchors h he) (ordinary d) (budget d : ℝ) := by
  have hv : List.ofFn (MinimumAreaPolygonalization.point (instanceOf d)) =
      (anchors h he).P :: (anchors h he).Q :: (anchors h he).A :: Anchors.B :: ordinary d := by
    rw [decoded]
    simp [vertices, Anchors.P, Anchors.Q, Anchors.A, Anchors.B, ordinary, Tiles.pt, realPt, anchors]
  refine ⟨⟨?_, by change 0 < (2 : ℕ); decide⟩, hv ▸ List.Perm.refl _, ordinary_inside h he,
    room h he, decoded_target h he⟩
  have hn := distinct_far (g := anchors h he) (l := ordinary d) (small_nodup h he)
    (ordinary_inside h he)
  rw [← hv, List.nodup_ofFn] at hn
  intro i j e
  apply hn
  simp only [MinimumAreaPolygonalization.point, e]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
