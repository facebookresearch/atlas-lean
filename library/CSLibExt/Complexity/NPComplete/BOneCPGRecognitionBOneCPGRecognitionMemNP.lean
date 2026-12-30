/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# B₁-CPG graph recognition belongs to NP

`MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.bOneCPGRecognition_mem_NP`
establishes polynomial certificate verification for B₁-CPG graph recognition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

open CliqueBOneVPG (BendPath legPoints pathPoints)
open PartitionIntoCliquesBZeroCPG (double)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

section Helpers

private abbrev Point := ℕ × ℕ
private abbrev Leg := Point × Point

private def legs (p : BendPath) : List Leg :=
  [(p.1, p.2.1), (p.2.1, p.2.2)]

private def lower (a b : Leg) : Point :=
  (max (min a.1.1 a.2.1) (min b.1.1 b.2.1), max (min a.1.2 a.2.2) (min b.1.2 b.2.2))

private def upper (a b : Leg) : Point :=
  (min (max a.1.1 a.2.1) (max b.1.1 b.2.1), min (max a.1.2 a.2.2) (max b.1.2 b.2.2))

private def box (s t r : Point) : Prop :=
  s.1 ≤ r.1 ∧ r.1 ≤ t.1 ∧ s.2 ≤ r.2 ∧ r.2 ≤ t.2

private theorem mem_both_legs (a b : Leg) (r : Point) :
    (r ∈ legPoints a.1 a.2 ∧ r ∈ legPoints b.1 b.2) ↔ box (lower a b) (upper a b) r := by
  simp only [legPoints, Set.mem_ofPred_eq, box, lower, upper, max_le_iff, le_min_iff]
  tauto

private theorem path_mem_iff (p : BendPath) (r : Point) :
    r ∈ pathPoints p ↔ ∃ a ∈ legs p, r ∈ legPoints a.1 a.2 := by
  simp [legs, pathPoints]

private def remap (f g : ℕ → ℕ) (r : Point) : Point := (f r.1, g r.2)

private def remapPath (f g : ℕ → ℕ) (p : BendPath) : BendPath :=
  (remap f g p.1, remap f g p.2.1, remap f g p.2.2)

private def remapLeg (f g : ℕ → ℕ) (a : Leg) : Leg :=
  (remap f g a.1, remap f g a.2)

private theorem legs_remap (f g : ℕ → ℕ) (p : BendPath) :
    legs (remapPath f g p) = (legs p).map (remapLeg f g) := rfl

private theorem mono_lower (f g : ℕ → ℕ) (hf : Monotone f) (hg : Monotone g) (a b : Leg) :
    lower (remapLeg f g a) (remapLeg f g b) = remap f g (lower a b) := by
  simp [lower, remapLeg, remap, hf.map_min, hf.map_max, hg.map_min, hg.map_max]

private theorem mono_upper (f g : ℕ → ℕ) (hf : Monotone f) (hg : Monotone g) (a b : Leg) :
    upper (remapLeg f g a) (remapLeg f g b) = remap f g (upper a b) := by
  simp [upper, remapLeg, remap, hf.map_min, hf.map_max, hg.map_min, hg.map_max]

private def overlaps (a b : Leg) : Prop := box (lower a b) (upper a b) (lower a b)

private def outsideEnds (p : BendPath) (r : Point) : Prop := r ≠ p.1 ∧ r ≠ p.2.2

-- A positive-width intersection has a point with an odd coordinate on the refined grid.
-- An intersection of zero width in both directions consists of its lower corner alone.
private def overlapsInside (p q : BendPath) (a b : Leg) : Prop :=
  overlaps a b ∧
    ((lower a b).1 < (upper a b).1 ∨ (lower a b).2 < (upper a b).2 ∨
      (outsideEnds p (lower a b) ∧ outsideEnds q (lower a b)))

private theorem overlap_iff (a b : Leg) :
    overlaps a b ↔ ∃ r, r ∈ legPoints a.1 a.2 ∧ r ∈ legPoints b.1 b.2 := by
  constructor
  · exact fun h => ⟨lower a b, (mem_both_legs a b _).2 h⟩
  · rintro ⟨r, hr⟩
    have h := (mem_both_legs a b r).1 hr
    exact ⟨le_rfl, h.1.trans h.2.1, le_rfl, h.2.2.1.trans h.2.2.2⟩

private theorem inside_iff (p q : BendPath) (a b : Leg) :
    overlapsInside p q a b ↔ ∃ r,
      (r ∈ legPoints (double a.1) (double a.2) ∧
        r ∈ legPoints (double b.1) (double b.2)) ∧
      (r ≠ double p.1 ∧ r ≠ double p.2.2) ∧ (r ≠ double q.1 ∧ r ≠ double q.2.2) := by
  let s := lower a b
  let t := upper a b
  have hd : Monotone (fun n : ℕ => 2 * n) := fun _ _ h => Nat.mul_le_mul_left 2 h
  have injDouble : Function.Injective double := by
    intro v w hv
    apply Prod.ext
    · have h := congrArg Prod.fst hv
      dsimp [double] at h
      omega
    · have h := congrArg Prod.snd hv
      dsimp [double] at h
      omega
  have hbox (r : Point) :
      (r ∈ legPoints (double a.1) (double a.2) ∧ r ∈ legPoints (double b.1) (double b.2)) ↔
        box (double s) (double t) r := by
    let f : ℕ → ℕ := (2 * ·)
    change (r ∈ legPoints (remapLeg f f a).1 (remapLeg f f a).2 ∧
      r ∈ legPoints (remapLeg f f b).1 (remapLeg f f b).2) ↔ _
    rw [mem_both_legs,
      mono_lower _ _ hd hd, mono_upper _ _ hd hd]
    rfl
  simp only [hbox]
  change (box s t s ∧ (s.1 < t.1 ∨ s.2 < t.2 ∨ outsideEnds p s ∧ outsideEnds q s)) ↔ _
  constructor
  · rintro ⟨⟨_, hx, _, hy⟩, h⟩
    rcases h with hx' | hy' | h
    · refine ⟨(2 * s.1 + 1, 2 * s.2), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp [box, double]; omega
      all_goals intro he; have hf := congrArg Prod.fst he; dsimp [double] at hf; omega
    · refine ⟨(2 * s.1, 2 * s.2 + 1), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp [box, double]; omega
      all_goals intro he; have hf := congrArg Prod.snd he; dsimp [double] at hf; omega
    · exact ⟨double s, by simpa [box, double] using And.intro hx hy,
        ⟨fun he => h.1.1 (injDouble he),
          fun he => h.1.2 (injDouble he)⟩,
        ⟨fun he => h.2.1 (injDouble he),
          fun he => h.2.2 (injDouble he)⟩⟩
  · rintro ⟨r, hr, hp, hq⟩
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hr
    dsimp [double] at hx₁ hx₂ hy₁ hy₂
    refine ⟨⟨le_rfl, by omega, le_rfl, by omega⟩, ?_⟩
    by_cases hx : s.1 < t.1
    · exact Or.inl hx
    by_cases hy : s.2 < t.2
    · exact Or.inr (Or.inl hy)
    have he : r = double s := Prod.ext (by dsimp [double]; omega) (by dsimp [double]; omega)
    subst r
    exact Or.inr (Or.inr ⟨⟨fun h => hp.1 (congrArg double h),
      fun h => hp.2 (congrArg double h)⟩,
      ⟨fun h => hq.1 (congrArg double h), fun h => hq.2 (congrArg double h)⟩⟩)

private def contacts (p q : BendPath) : Prop :=
  ∃ a ∈ legs p, ∃ b ∈ legs q, overlaps a b

private def interiorContact (p q : BendPath) : Prop :=
  ∃ a ∈ legs p, ∃ b ∈ legs q, overlapsInside p q a b

private theorem contact_iff (p q : BendPath) :
    contacts p q ↔ (pathPoints p ∩ pathPoints q).Nonempty := by
  simp only [contacts, overlap_iff, Set.Nonempty, Set.mem_inter_iff, path_mem_iff]
  constructor
  · rintro ⟨a, ha, b, hb, r, hr, hs⟩
    exact ⟨r, ⟨a, ha, hr⟩, ⟨b, hb, hs⟩⟩
  · rintro ⟨r, ⟨a, ha, hr⟩, ⟨b, hb, hs⟩⟩
    exact ⟨a, ha, b, hb, r, hr, hs⟩

private theorem interior_iff (p q : BendPath) :
    interiorContact p q ↔ (interiorPoints p ∩ interiorPoints q).Nonempty := by
  simp only [interiorContact, inside_iff, Set.Nonempty, Set.mem_inter_iff, interiorPoints,
    Set.mem_sdiff, path_mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  change _ ↔ ∃ r,
    ((∃ a ∈ legs (remapPath (2 * ·) (2 * ·) p), r ∈ legPoints a.1 a.2) ∧ _) ∧
      ((∃ b ∈ legs (remapPath (2 * ·) (2 * ·) q), r ∈ legPoints b.1 b.2) ∧ _)
  simp only [legs_remap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, r, ⟨hr, hs⟩, hp, hq⟩
    exact ⟨r, ⟨⟨_, ⟨a, ha, rfl⟩, hr⟩, hp⟩, ⟨⟨_, ⟨b, hb, rfl⟩, hs⟩, hq⟩⟩
  · rintro ⟨r, ⟨⟨_, ⟨a, ha, rfl⟩, hr⟩, hp⟩, ⟨⟨_, ⟨b, hb, rfl⟩, hs⟩, hq⟩⟩
    exact ⟨a, ha, b, hb, r, ⟨hr, hs⟩, hp, hq⟩

private def nodes (p : BendPath) : List Point := [p.1, p.2.1, p.2.2]

-- Ranking only the coordinates used by the certificate preserves the order of all leg bounds.
private def rank (s : Finset ℕ) (v : ℕ) : ℕ := (s.filter (· < v)).card

private theorem rank_mono (s : Finset ℕ) : Monotone (rank s) := by
  intro a b hab
  exact Finset.card_le_card (by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le hab⟩)

private theorem rank_lt (s : Finset ℕ) {a b : ℕ} (ha : a ∈ s) :
    rank s a < rank s b ↔ a < b := by
  constructor
  · intro h
    exact lt_of_not_ge fun hn => (not_lt_of_ge (rank_mono s hn)) h
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans h⟩
    · intro he
      have hm : a ∈ s.filter (· < b) := Finset.mem_filter.mpr ⟨ha, h⟩
      rw [← he] at hm
      exact (lt_irrefl a) (Finset.mem_filter.mp hm).2

private def supported (X Y : Finset ℕ) (r : Point) : Prop := r.1 ∈ X ∧ r.2 ∈ Y

private theorem ranked_le (X : Finset ℕ) {a b : ℕ} (hb : b ∈ X) :
    rank X a ≤ rank X b ↔ a ≤ b := by
  rw [← not_lt, rank_lt X hb, not_lt]

private theorem ranked_eq (X : Finset ℕ) {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X) :
    rank X a = rank X b ↔ a = b := by
  rw [le_antisymm_iff, ranked_le X hb, ranked_le X ha, le_antisymm_iff]

private theorem ranked_point_eq {X Y : Finset ℕ} {a b : Point}
    (ha : supported X Y a) (hb : supported X Y b) :
    remap (rank X) (rank Y) a = remap (rank X) (rank Y) b ↔ a = b := by
  rw [Prod.ext_iff, Prod.ext_iff (x := a)]
  simp only [remap, ranked_eq X ha.1 hb.1, ranked_eq Y ha.2 hb.2]

private theorem ranked_path {X Y : Finset ℕ} {p : BendPath}
    (hp : ∀ r ∈ nodes p, supported X Y r) :
    IsOneBendPath (remapPath (rank X) (rank Y) p) ↔ IsOneBendPath p := by
  have ha := hp p.1 (by simp [nodes])
  have hc := hp p.2.1 (by simp [nodes])
  have hb := hp p.2.2 (by simp [nodes])
  change (¬ remap (rank X) (rank Y) p.1 = remap (rank X) (rank Y) p.2.2 ∧ _) ↔ _
  rw [ranked_point_eq ha hb]
  simp only [IsOneBendPath, remapPath, remap, ranked_eq Y ha.2 hc.2, ranked_eq X hc.1 hb.1,
    ranked_eq X ha.1 hc.1, ranked_eq Y hc.2 hb.2]

private theorem leg_supported {X Y : Finset ℕ} {p : BendPath} {a : Leg}
    (hp : ∀ r ∈ nodes p, supported X Y r) (ha : a ∈ legs p) :
    supported X Y a.1 ∧ supported X Y a.2 := by
  simp only [legs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact ⟨hp _ (by simp [nodes]), hp _ (by simp [nodes])⟩

private theorem bounds_supported {X Y : Finset ℕ} {a b : Leg}
    (ha : supported X Y a.1 ∧ supported X Y a.2)
    (hb : supported X Y b.1 ∧ supported X Y b.2) :
    supported X Y (lower a b) ∧ supported X Y (upper a b) :=
  ⟨⟨Std.MaxEqOr.elim (Std.MinEqOr.elim ha.1.1 ha.2.1) (Std.MinEqOr.elim hb.1.1 hb.2.1),
      Std.MaxEqOr.elim (Std.MinEqOr.elim ha.1.2 ha.2.2) (Std.MinEqOr.elim hb.1.2 hb.2.2)⟩,
    ⟨Std.MinEqOr.elim (Std.MaxEqOr.elim ha.1.1 ha.2.1) (Std.MaxEqOr.elim hb.1.1 hb.2.1),
      Std.MinEqOr.elim (Std.MaxEqOr.elim ha.1.2 ha.2.2) (Std.MaxEqOr.elim hb.1.2 hb.2.2)⟩⟩

private theorem ranked_overlap {X Y : Finset ℕ} {a b : Leg}
    (ha : supported X Y a.1 ∧ supported X Y a.2)
    (hb : supported X Y b.1 ∧ supported X Y b.2) :
    overlaps (remapLeg (rank X) (rank Y) a) (remapLeg (rank X) (rank Y) b) ↔ overlaps a b := by
  have ht := (bounds_supported ha hb).2
  simp [overlaps, box, mono_lower _ _ (rank_mono X) (rank_mono Y),
    mono_upper _ _ (rank_mono X) (rank_mono Y), remap, ranked_le X ht.1, ranked_le Y ht.2]

private theorem ranked_inside {X Y : Finset ℕ} {p q : BendPath} {a b : Leg}
    (hp : ∀ r ∈ nodes p, supported X Y r) (hq : ∀ r ∈ nodes q, supported X Y r)
    (ha : a ∈ legs p) (hb : b ∈ legs q) :
    overlapsInside (remapPath (rank X) (rank Y) p) (remapPath (rank X) (rank Y) q)
      (remapLeg (rank X) (rank Y) a) (remapLeg (rank X) (rank Y) b) ↔ overlapsInside p q a b := by
  have hA := leg_supported hp ha
  have hB := leg_supported hq hb
  have hs := (bounds_supported hA hB).1
  unfold overlapsInside
  rw [ranked_overlap hA hB, mono_lower _ _ (rank_mono X) (rank_mono Y),
    mono_upper _ _ (rank_mono X) (rank_mono Y)]
  change (_ ∧ (rank X (lower a b).1 < rank X (upper a b).1 ∨
    rank Y (lower a b).2 < rank Y (upper a b).2 ∨ _)) ↔ _
  simp only [rank_lt X hs.1, rank_lt Y hs.2, outsideEnds, remapPath, ne_eq,
    ranked_point_eq hs (hp p.1 (by simp [nodes])), ranked_point_eq hs (hp p.2.2 (by simp [nodes])),
    ranked_point_eq hs (hq q.1 (by simp [nodes])), ranked_point_eq hs (hq q.2.2 (by simp [nodes]))]

private theorem ranked_contacts {X Y : Finset ℕ} {p q : BendPath}
    (hp : ∀ r ∈ nodes p, supported X Y r) (hq : ∀ r ∈ nodes q, supported X Y r) :
    contacts (remapPath (rank X) (rank Y) p) (remapPath (rank X) (rank Y) q) ↔ contacts p q := by
  simp only [contacts, legs_remap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a, ha, b, hb, (ranked_overlap (leg_supported hp ha) (leg_supported hq hb)).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩,
      (ranked_overlap (leg_supported hp ha) (leg_supported hq hb)).mpr h⟩

private theorem ranked_interiors {X Y : Finset ℕ} {p q : BendPath}
    (hp : ∀ r ∈ nodes p, supported X Y r) (hq : ∀ r ∈ nodes q, supported X Y r) :
    interiorContact (remapPath (rank X) (rank Y) p) (remapPath (rank X) (rank Y) q) ↔
      interiorContact p q := by
  simp only [interiorContact, legs_remap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a, ha, b, hb, (ranked_inside hp hq ha hb).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (ranked_inside hp hq ha hb).mpr h⟩

private abbrev Record := ℕ × BendPath

private def edgeBetween (es : List Point) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

private def covers (ps : List Record) (u : ℕ) : Prop := ∃ r ∈ ps, r.1 = u

private def pathsOK (es : List Point) (ps : List Record) : Prop :=
  (∀ e ∈ es, covers ps e.1 ∧ covers ps e.2) ∧
  (∀ r ∈ ps, IsOneBendPath r.2) ∧
  ∀ r ∈ ps, ∀ s ∈ ps, (r.1 = s.1 → r.2 = s.2) ∧
    (r.1 ≠ s.1 → ¬ interiorContact r.2 s.2 ∧ (edgeBetween es r.1 s.1 ↔ contacts r.2 s.2))

private theorem adj_iff {i : BOneCPGRecognitionInstance} (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ edgeBetween i.2 u.val v.val := Iff.rfl

private def freshPath (k u : ℕ) : BendPath := ((k, u), (k + 1, u), (k + 1, u))

private theorem freshPath_valid (k u : ℕ) : IsOneBendPath (freshPath k u) := by
  simp [freshPath, IsOneBendPath]

private theorem freshPath_y (f g : ℕ → ℕ) (k u : ℕ) {r : Point}
    (hr : r ∈ pathPoints (remapPath f g (freshPath k u))) : r.2 = g u := by
  rcases hr with h | h <;>
    exact le_antisymm (by simpa only [freshPath, remapPath, remap, max_self] using h.2.2.2)
      (by simpa only [freshPath, remapPath, remap, min_self] using h.2.2.1)

private theorem freshPath_x (f g : ℕ → ℕ) (hf : Monotone f) (k u : ℕ) {r : Point}
    (hr : r ∈ pathPoints (remapPath f g (freshPath k u))) : f k ≤ r.1 := by
  rcases hr with h | h
  · exact (min_eq_left (hf (Nat.le_succ k))) ▸ h.1
  · exact (hf (Nat.le_succ k)).trans
      (by simpa only [freshPath, remapPath, remap, min_self] using h.1)

private theorem path_x_lt (p : BendPath) (k : ℕ) (f g : ℕ → ℕ)
    (hf : StrictMono f) (hp : ∀ a ∈ nodes p, a.1 < k) {r : Point}
    (hr : r ∈ pathPoints (remapPath f g p)) : r.1 < f k := by
  have ha := hf (hp p.1 (by simp [nodes]))
  have hc := hf (hp p.2.1 (by simp [nodes]))
  have hb := hf (hp p.2.2 (by simp [nodes]))
  rcases hr with h | h
  · exact lt_of_le_of_lt h.2.1 (max_lt ha hc)
  · exact lt_of_le_of_lt h.2.1 (max_lt hc hb)

-- Extend the listed representation by placing missing vertices on separate horizontal lines.
private theorem paths_sound {i : BOneCPGRecognitionInstance} {ps : List Record}
    (h : pathsOK i.2 ps) : BOneCPGRecognitionFeasible i := by
  classical
  let k := 1 + ((ps.flatMap fun r => (nodes r.2).map Prod.fst).foldr max 0)
  have hk (r : Record) (hr : r ∈ ps) (a : Point) (ha : a ∈ nodes r.2) : a.1 < k := by
    have hm : a.1 ∈ ps.flatMap (fun r => (nodes r.2).map Prod.fst) :=
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have bound (xs : List ℕ) (x : ℕ) (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
      induction xs with
      | nil => simp at hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hh
        · exact le_max_left _ _
        · exact (ih hh).trans (le_max_right _ _)
    have := bound _ _ hm
    dsimp [k]
    omega
  let P (u : Fin i.1) : BendPath :=
    if hu : covers ps u.val then (Classical.choose hu).2 else freshPath k u.val
  have known (u : Fin i.1) (hu : covers ps u.val) :
      ∃ r ∈ ps, r.1 = u.val ∧ P u = r.2 := by
    exact ⟨Classical.choose hu, (Classical.choose_spec hu).1,
      (Classical.choose_spec hu).2, dite_eq_left hu⟩
  have missing (u : Fin i.1) (hu : ¬ covers ps u.val) : P u = freshPath k u.val := dite_eq_right hu
  have separate (u v : Fin i.1) (hne : u ≠ v) (hu : ¬ covers ps u.val)
      (f g : ℕ → ℕ) (hf : StrictMono f) (hg : StrictMono g) :
      ¬ (pathPoints (remapPath f g (P u)) ∩ pathPoints (remapPath f g (P v))).Nonempty := by
    rintro ⟨a, ha, hb⟩
    rw [missing u hu] at ha
    by_cases hv : covers ps v.val
    · obtain ⟨r, hr, -, he⟩ := known _ hv
      rw [he] at hb
      exact (not_lt_of_ge (freshPath_x f g hf.monotone k _ ha)) (path_x_lt _ _ _ _ hf (hk r hr) hb)
    · rw [missing v hv] at hb
      have he := (freshPath_y f g k _ ha).symm.trans (freshPath_y f g k _ hb)
      exact hne (Fin.ext (hg.injective he))
  have noEdge (u v : Fin i.1) (hu : ¬ covers ps u.val) : ¬ (Graph i).Adj u v := by
    intro he
    rcases ((adj_iff u v).1 he).2 with he | he
    · exact hu (h.1 _ he).1
    · exact hu (h.1 _ he).2
  have noInside (u v : Fin i.1) (hne : u ≠ v) (hu : ¬ covers ps u.val) :
      interiorPoints (P u) ∩ interiorPoints (P v) = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨a, ha, hb⟩
    exact separate u v hne hu _ _ (fun _ _ hlt => by omega) (fun _ _ hlt => by omega)
      ⟨a, ha.1, hb.1⟩
  have noContact (u v : Fin i.1) (hne : u ≠ v) (hu : ¬ covers ps u.val) :
      ¬ (pathPoints (P u) ∩ pathPoints (P v)).Nonempty := by
    have he (p : BendPath) : remapPath id id p = p := rfl
    simpa only [he] using separate u v hne hu id id strictMono_id strictMono_id
  refine ⟨P, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : covers ps u.val
    · obtain ⟨r, hr, -, he⟩ := known _ hu
      rw [he]
      exact h.2.1 r hr
    · rw [missing u hu]
      exact freshPath_valid _ _
  · intro u v hne
    by_cases hu : covers ps u.val
    · by_cases hv : covers ps v.val
      · obtain ⟨r, hr, hru, he⟩ := known _ hu
        obtain ⟨s, hs, hsv, hf⟩ := known _ hv
        rw [he, hf, ← Set.not_nonempty_iff_eq_empty, ← interior_iff]
        exact ((h.2.2 r hr s hs).2 (fun e => hne (Fin.ext (hru.symm.trans (e.trans hsv))))).1
      · rw [Set.inter_comm]
        exact noInside v u hne.symm hv
    · exact noInside u v hne hu
  · intro u v hne
    by_cases hu : covers ps u.val
    · by_cases hv : covers ps v.val
      · obtain ⟨r, hr, hru, he⟩ := known _ hu
        obtain ⟨s, hs, hsv, hf⟩ := known _ hv
        have hAdj : (Graph i).Adj u v ↔ edgeBetween i.2 u.val v.val :=
          ⟨fun h => ((adj_iff u v).1 h).2, fun h => (adj_iff u v).2 ⟨hne, h⟩⟩
        rw [hAdj, he, hf, ← contact_iff, ← hru, ← hsv]
        exact ((h.2.2 r hr s hs).2 (fun e => hne (Fin.ext (hru.symm.trans (e.trans hsv))))).2
      · rw [Set.inter_comm]
        exact iff_of_false (fun he => noEdge v u hv he.symm) (noContact v u hne.symm hv)
    · exact iff_of_false (noEdge u v hu) (noContact u v hne hu)

private theorem paths_complete {i : BOneCPGRecognitionInstance} (hw : WellFormed i)
    (h : BOneCPGRecognitionFeasible i) :
    ∃ ps : List Record, pathsOK i.2 ps ∧ ps.length = 2 * i.2.length ∧
      ∀ r ∈ ps, r.1 < i.1 ∧ ∀ a ∈ nodes r.2, a.1 ≤ 6 * i.2.length ∧ a.2 ≤ 6 * i.2.length := by
  classical
  obtain ⟨P, hP, hI, hC⟩ := h
  let vertices := i.2.flatMap fun e => [e.1, e.2]
  have hVertices (v : ℕ) (hv : v ∈ vertices) : v < i.1 := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    have h := hw.2 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h.1
    · exact h.2.1
  let vs : List (Fin i.1) := vertices.attach.map fun v => ⟨v.1, hVertices v.1 v.2⟩
  have hl : vs.length = 2 * i.2.length := by
    simp only [vs, List.length_map, List.length_attach, vertices, List.length_flatMap]
    induction i.2 with
    | nil => rfl
    | cons _ es ih =>
      change 2 + (es.map fun _ => 2).sum = 2 * (es.length + 1)
      change (es.map fun _ => 2).sum = 2 * es.length at ih
      omega
  let points := vs.flatMap fun v => nodes (P v)
  let X := (points.map Prod.fst).toFinset
  let Y := (points.map Prod.snd).toFinset
  have hlen : points.length = 3 * vs.length := by
    simp only [points, List.length_flatMap, nodes]
    induction vs with
    | nil => rfl
    | cons _ vs ih =>
      change 3 + (vs.map fun _ => 3).sum = 3 * (vs.length + 1)
      change (vs.map fun _ => 3).sum = 3 * vs.length at ih
      omega
  have hs (v : Fin i.1) (hv : v ∈ vs) (a : Point) (ha : a ∈ nodes (P v)) : supported X Y a := by
    have hp : a ∈ points := List.mem_flatMap.mpr ⟨v, hv, ha⟩
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, hp, rfl⟩),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, hp, rfl⟩)⟩
  let ps := vs.map fun v => (v.val, remapPath (rank X) (rank Y) (P v))
  refine ⟨ps, ⟨?_, ?_, ?_⟩, by simpa only [ps, List.length_map] using hl, ?_⟩
  · intro e he
    have make (a : ℕ) (ha : a ∈ [e.1, e.2]) : covers ps a := by
      have hv : a ∈ vertices := List.mem_flatMap.mpr ⟨e, he, ha⟩
      let v : Fin i.1 := ⟨a, hVertices a hv⟩
      have hv' : v ∈ vs := List.mem_map.mpr ⟨⟨a, hv⟩, List.mem_attach _ _, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨v, hv', rfl⟩, rfl⟩
    exact ⟨make _ (by simp), make _ (by simp)⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact (ranked_path (hs v hv)).mpr (hP v)
  · intro r hr s hs'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs'
    refine ⟨fun e => congrArg (fun j => remapPath (rank X) (rank Y) (P j)) (Fin.ext e), ?_⟩
    intro huv
    have hne : u ≠ v := fun e => huv (congrArg Fin.val e)
    simp only [ranked_interiors (hs u hu) (hs v hv), ranked_contacts (hs u hu) (hs v hv)]
    exact ⟨fun he => Set.not_nonempty_iff_eq_empty.mpr (hI u v hne) ((interior_iff _ _).1 he),
      (Iff.intro (fun he => (adj_iff u v).2 ⟨hne, he⟩)
        (fun he => ((adj_iff u v).1 he).2)).trans ((hC u v hne).trans (contact_iff _ _).symm)⟩
  · intro r hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨v.isLt, ?_⟩
    intro a ha
    have bound (f : Point → ℕ) (t : ℕ) :
        rank (points.map f).toFinset t ≤ points.length :=
      (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by simp))
    have hX := bound Prod.fst
    have hY := bound Prod.snd
    simp only [nodes, remapPath, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact
      ⟨(hX _).trans (by omega), (hY _).trans (by omega)⟩

private def check (z : BOneCPGRecognitionInstance × List Record) : Bool :=
  let es := z.1.2
  let ps := z.2
  let covered (u : ℕ) := ps.any fun r => decide (r.1 = u)
  (decide (es.dedup = es) && es.all fun e =>
    decide (e.1 < z.1.1 ∧ e.2 < z.1.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)) &&
  (es.all fun e => covered e.1 && covered e.2) &&
  (ps.all fun r => @decide (IsOneBendPath r.2) (by unfold IsOneBendPath; infer_instance)) &&
  ps.all fun r => ps.all fun s =>
    if r.1 = s.1 then decide (r.2 = s.2) else
      @decide (¬ interiorContact r.2 s.2 ∧ (edgeBetween es r.1 s.1 ↔ contacts r.2 s.2)) (by
        unfold interiorContact contacts edgeBetween overlapsInside overlaps box outsideEnds
        infer_instance)

private theorem check_iff (i : BOneCPGRecognitionInstance) (ps : List Record) :
    check (i, ps) = true ↔ WellFormed i ∧ pathsOK i.2 ps := by
  simp only [check, WellFormed, pathsOK, covers, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.dedup_eq_self, and_assoc, ite_eq_iff']

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check IsOneBendPath interiorContact contacts edgeBetween overlapsInside overlaps box
    outsideEnds legs lower upper
  simp only [ne_eq, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, decide_not, Nat.min_def, Nat.max_def]
  fun_prop

private theorem record_length (r : Record) (B : ℕ) (hv : r.1.size ≤ B)
    (hp : ∀ a ∈ nodes r.2, a.1.size ≤ B ∧ a.2.size ≤ B) :
    (bitEncode r).length ≤ 17 * B + 8 := by
  have hpoint (a : Point) (ha : a ∈ nodes r.2) : (bitEncode a).length ≤ 3 * B + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨h₁, h₂⟩ := hp a ha
    omega
  have ha := hpoint r.2.1 (by simp [nodes])
  have hc := hpoint r.2.2.1 (by simp [nodes])
  have hb := hpoint r.2.2.2 (by simp [nodes])
  rw [length_bitEncode_prod r, length_bitEncode_prod r.2, length_bitEncode_prod r.2.2,
    BinaryNatEncoding.length_bitEncode]
  omega

-- For the list from `paths_complete`, bound label sizes by the size of the vertex count
-- and coordinate sizes by six times the edge count.
private theorem records_length {i : BOneCPGRecognitionInstance} {ps : List Record}
    (hlen : ps.length = 2 * i.2.length)
    (h : ∀ r ∈ ps, r.1 < i.1 ∧ ∀ a ∈ nodes r.2, a.1 ≤ 6 * i.2.length ∧ a.2 ≤ 6 * i.2.length) :
    (bitEncode ps).length ≤ 2 * (bitEncode i).length * (204 * (bitEncode i).length + 17) := by
  have hi := length_bitEncode_prod i
  rw [BinaryNatEncoding.length_bitEncode] at hi
  have hm := length_le_length_bitEncode i.2
  have hrec (r : Record) (hr : r ∈ ps) :
      (bitEncode r).length ≤ 17 * (6 * (bitEncode i).length) + 8 := by
    obtain ⟨hu, hp⟩ := h r hr
    apply record_length
    · exact (Nat.size_le_size hu.le).trans (by omega)
    · intro a ha
      obtain ⟨hx, hy⟩ := hp a ha
      exact ⟨(size_le_self _).trans (by omega), (size_le_self _).trans (by omega)⟩
  exact (length_bitEncode_list_le hrec).trans (Nat.mul_le_mul (by omega) (by omega))

end Helpers

open Polynomial (C X) in
/-- **`B₁`-CPG GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bOneCPGRecognition_mem_NP :
    bOneCPGRecognitionDec ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have pathC := polyCanonical_prod pc (polyCanonical_prod pc pc)
  have pathD := polyDecodable_prod pd (polyDecodable_prod pd pd)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BOneCPGRecognitionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list pc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list pd))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat pathC))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pathD))
    ?_ polyCheck ?_ (C 2 * X * (C 204 * X + C 17)) ?_
  · intro x
    cases hx : bitDecode (α := BOneCPGRecognitionInstance) x <;> simp [bOneCPGRecognitionDec, hx]
  · intro i ps h
    obtain ⟨hw, hp⟩ := (check_iff i ps).mp h
    exact ⟨hw, paths_sound hp⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨ps, hp, hlen, hcoords⟩ := paths_complete hw hf
    refine ⟨ps, (check_iff i ps).mpr ⟨hw, hp⟩, ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      using records_length (i := i) hlen hcoords

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
