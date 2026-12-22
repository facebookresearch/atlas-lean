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
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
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
open Computability (decodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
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

private theorem min_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    min a b ∈ S := by
  by_cases h : a ≤ b
  · simpa [min_eq_left h] using ha
  · simpa [min_eq_right (by omega : b ≤ a)] using hb

private theorem max_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    max a b ∈ S := by
  by_cases h : a ≤ b
  · simpa [max_eq_right h] using hb
  · simpa [max_eq_left (by omega : b ≤ a)] using ha

private theorem bounds_supported {X Y : Finset ℕ} {a b : Leg}
    (ha : supported X Y a.1 ∧ supported X Y a.2)
    (hb : supported X Y b.1 ∧ supported X Y b.2) :
    supported X Y (lower a b) ∧ supported X Y (upper a b) :=
  ⟨⟨max_mem (min_mem ha.1.1 ha.2.1) (min_mem hb.1.1 hb.2.1),
      max_mem (min_mem ha.1.2 ha.2.2) (min_mem hb.1.2 hb.2.2)⟩,
    ⟨min_mem (max_mem ha.1.1 ha.2.1) (max_mem hb.1.1 hb.2.1),
      min_mem (max_mem ha.1.2 ha.2.2) (max_mem hb.1.2 hb.2.2)⟩⟩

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

private abbrev Bits := List Bool
-- The verifier reads framed payloads and compares their decoded values.
private abbrev RawPoint := Bits × Bits
private abbrev RawPath := RawPoint × RawPoint × RawPoint

private def pointFields (x : Bits) : RawPoint := (firstFrame x, afterFrame x)

private def pathFields (x : Bits) : RawPath :=
  (pointFields (firstFrame x), pointFields (firstFrame (afterFrame x)),
    pointFields (afterFrame (afterFrame x)))

private def pointValue (p : RawPoint) : Point := (decodeNat p.1, decodeNat p.2)

private def pathValue (p : RawPath) : BendPath :=
  (pointValue p.1, pointValue p.2.1, pointValue p.2.2)

private theorem value_nat {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem pointValue_fields {x : Bits} {p : Point} (h : bitDecode x = some p) :
    pointValue (pointFields x) = p :=
  Prod.ext (value_nat (decode_pair_fields h).1) (value_nat (decode_pair_fields h).2)

private theorem pathValue_fields {x : Bits} {p : BendPath} (h : bitDecode x = some p) :
    pathValue (pathFields x) = p := by
  have h₁ := decode_pair_fields h
  have h₂ := decode_pair_fields h₁.2
  exact Prod.ext (pointValue_fields h₁.1)
    (Prod.ext (pointValue_fields h₂.1) (pointValue_fields h₂.2))

private def rawMin (x y : Bits) : Bits := if decodeNat x < decodeNat y then x else y

private def rawMax (x y : Bits) : Bits := if decodeNat x < decodeNat y then y else x

private theorem rawMin_value (x y : Bits) :
    decodeNat (rawMin x y) = min (decodeNat x) (decodeNat y) := by
  unfold rawMin
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

private theorem rawMax_value (x y : Bits) :
    decodeNat (rawMax x y) = max (decodeNat x) (decodeNat y) := by
  unfold rawMax
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

private def rawLower (a b c d : RawPoint) : RawPoint :=
  (rawMax (rawMin a.1 b.1) (rawMin c.1 d.1), rawMax (rawMin a.2 b.2) (rawMin c.2 d.2))

private def rawUpper (a b c d : RawPoint) : RawPoint :=
  (rawMin (rawMax a.1 b.1) (rawMax c.1 d.1), rawMin (rawMax a.2 b.2) (rawMax c.2 d.2))

private theorem rawLower_value (a b c d : RawPoint) :
    pointValue (rawLower a b c d) =
      lower (pointValue a, pointValue b) (pointValue c, pointValue d) := by
  simp [pointValue, rawLower, lower, rawMin_value, rawMax_value]

private theorem rawUpper_value (a b c d : RawPoint) :
    pointValue (rawUpper a b c d) =
      upper (pointValue a, pointValue b) (pointValue c, pointValue d) := by
  simp [pointValue, rawUpper, upper, rawMin_value, rawMax_value]

private theorem not_bool_true (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

private def equalRaw (a b : RawPoint) : Bool :=
  decide (decodeNat a.1 = decodeNat b.1) && decide (decodeNat a.2 = decodeNat b.2)

private theorem equalRaw_iff (a b : RawPoint) : equalRaw a b = true ↔ pointValue a = pointValue b :=
  by simp [equalRaw, pointValue]

private def validRaw (p : RawPath) : Bool :=
  !equalRaw p.1 p.2.2 &&
    ((decide (decodeNat p.1.2 = decodeNat p.2.1.2) &&
      decide (decodeNat p.2.1.1 = decodeNat p.2.2.1)) ||
      (decide (decodeNat p.1.1 = decodeNat p.2.1.1) &&
        decide (decodeNat p.2.1.2 = decodeNat p.2.2.2)))

private theorem validRaw_iff (p : RawPath) : validRaw p = true ↔ IsOneBendPath (pathValue p) := by
  simp only [validRaw, IsOneBendPath, Bool.and_eq_true, Bool.or_eq_true, not_bool_true,
    equalRaw_iff, decide_eq_true_eq, pathValue, pointValue, ne_eq]

private def boxRaw (s t : RawPoint) : Bool :=
  !decide (decodeNat t.1 < decodeNat s.1) && !decide (decodeNat t.2 < decodeNat s.2)

private theorem boxRaw_iff (s t : RawPoint) :
    boxRaw s t = true ↔ box (pointValue s) (pointValue t) (pointValue s) :=
  by simp [boxRaw, box, pointValue, not_lt]

private def hitRaw (a b c d : RawPoint) : Bool := boxRaw (rawLower a b c d) (rawUpper a b c d)

private def endsRaw (p : RawPath) (r : RawPoint) : Bool := !equalRaw r p.1 && !equalRaw r p.2.2

private theorem endsRaw_iff (p : RawPath) (r : RawPoint) :
    endsRaw p r = true ↔ outsideEnds (pathValue p) (pointValue r) := by
  simp only [endsRaw, Bool.and_eq_true, not_bool_true, equalRaw_iff,
    outsideEnds, pathValue, ne_eq]

private def insideRaw (p q : RawPath) (a b c d : RawPoint) : Bool :=
  let s := rawLower a b c d
  let t := rawUpper a b c d
  boxRaw s t && (decide (decodeNat s.1 < decodeNat t.1) ||
    decide (decodeNat s.2 < decodeNat t.2) || (endsRaw p s && endsRaw q s))

private theorem hitRaw_iff (a b c d : RawPoint) :
    hitRaw a b c d = true ↔ overlaps (pointValue a, pointValue b) (pointValue c, pointValue d) := by
  simp only [hitRaw, boxRaw_iff, rawLower_value, rawUpper_value, overlaps]

private theorem insideRaw_iff (p q : RawPath) (a b c d : RawPoint) :
    insideRaw p q a b c d = true ↔ overlapsInside (pathValue p) (pathValue q)
      (pointValue a, pointValue b) (pointValue c, pointValue d) := by
  simp only [insideRaw, Bool.and_eq_true, Bool.or_eq_true, boxRaw_iff, decide_eq_true_eq,
    endsRaw_iff, overlapsInside, overlaps, ← show ∀ r : RawPoint, (pointValue r).1 = decodeNat r.1
      from fun _ => rfl, ← show ∀ r : RawPoint, (pointValue r).2 = decodeNat r.2 from fun _ => rfl,
    rawLower_value, rawUpper_value]
  tauto

private def legPairs (test : RawPoint → RawPoint → RawPoint → RawPoint → Bool)
    (p q : RawPath) : Bool :=
  test p.1 p.2.1 q.1 q.2.1 || test p.1 p.2.1 q.2.1 q.2.2 ||
    test p.2.1 p.2.2 q.1 q.2.1 || test p.2.1 p.2.2 q.2.1 q.2.2

private theorem contactRaw_iff (p q : RawPath) :
    legPairs hitRaw p q = true ↔ contacts (pathValue p) (pathValue q) := by
  simp only [legPairs, Bool.or_eq_true, hitRaw_iff, contacts, legs, pathValue,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

private theorem interiorRaw_iff (p q : RawPath) :
    legPairs (insideRaw p q) p q = true ↔ interiorContact (pathValue p) (pathValue q) := by
  simp only [legPairs, Bool.or_eq_true, insideRaw_iff, interiorContact, legs, pathValue,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  tauto

private def PolyPoint (f : Bits → RawPoint) : Prop :=
  IsPolyTime (fun x => (f x).1) ∧ IsPolyTime (fun x => (f x).2)

private def PolyPath (f : Bits → RawPath) : Prop :=
  PolyPoint (fun x => (f x).1) ∧ PolyPoint (fun x => (f x).2.1) ∧ PolyPoint (fun x => (f x).2.2)

private theorem polyPointFields {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyPoint (fun x => pointFields (f x)) := ⟨hf.comp polyFirstFrame, hf.comp polyAfterFrame⟩

private theorem polyPathFields {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyPath (fun x => pathFields (f x)) :=
  ⟨polyPointFields (hf.comp polyFirstFrame),
    polyPointFields ((hf.comp polyAfterFrame).comp polyFirstFrame),
    polyPointFields ((hf.comp polyAfterFrame).comp polyAfterFrame)⟩

private theorem polyRawMin {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => rawMin (f x) (g x)) := by
  simpa only [rawMin, decide_eq_true_eq] using polyIte (polyNatLt hf hg) hf hg

private theorem polyRawMax {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => rawMax (f x) (g x)) := by
  simpa only [rawMax, decide_eq_true_eq] using polyIte (polyNatLt hf hg) hg hf

private theorem polyRawLower {a b c d : Bits → RawPoint}
    (ha : PolyPoint a) (hb : PolyPoint b) (hc : PolyPoint c) (hd : PolyPoint d) :
    PolyPoint (fun x => rawLower (a x) (b x) (c x) (d x)) :=
  ⟨polyRawMax (polyRawMin ha.1 hb.1) (polyRawMin hc.1 hd.1),
    polyRawMax (polyRawMin ha.2 hb.2) (polyRawMin hc.2 hd.2)⟩

private theorem polyRawUpper {a b c d : Bits → RawPoint}
    (ha : PolyPoint a) (hb : PolyPoint b) (hc : PolyPoint c) (hd : PolyPoint d) :
    PolyPoint (fun x => rawUpper (a x) (b x) (c x) (d x)) :=
  ⟨polyRawMin (polyRawMax ha.1 hb.1) (polyRawMax hc.1 hd.1),
    polyRawMin (polyRawMax ha.2 hb.2) (polyRawMax hc.2 hd.2)⟩

private theorem polyEqualRaw {a b : Bits → RawPoint} (ha : PolyPoint a) (hb : PolyPoint b) :
    IsPolyTime (fun x => equalRaw (a x) (b x)) :=
  IsPolyTime.combine Bool.and (polyNatEq ha.1 hb.1) (polyNatEq ha.2 hb.2)

private theorem polyValidRaw {p : Bits → RawPath} (hp : PolyPath p) :
    IsPolyTime (fun x => validRaw (p x)) :=
  IsPolyTime.combine Bool.and (polyNotB (polyEqualRaw hp.1 hp.2.2)) (IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq hp.1.2 hp.2.1.2) (polyNatEq hp.2.1.1 hp.2.2.1))
    (IsPolyTime.combine Bool.and (polyNatEq hp.1.1 hp.2.1.1) (polyNatEq hp.2.1.2 hp.2.2.2)))

private theorem polyBoxRaw {s t : Bits → RawPoint} (hs : PolyPoint s) (ht : PolyPoint t) :
    IsPolyTime (fun x => boxRaw (s x) (t x)) :=
  IsPolyTime.combine Bool.and (polyNotB (polyNatLt ht.1 hs.1)) (polyNotB (polyNatLt ht.2 hs.2))

private theorem polyHitRaw {a b c d : Bits → RawPoint}
    (ha : PolyPoint a) (hb : PolyPoint b) (hc : PolyPoint c) (hd : PolyPoint d) :
    IsPolyTime (fun x => hitRaw (a x) (b x) (c x) (d x)) :=
  polyBoxRaw (polyRawLower ha hb hc hd) (polyRawUpper ha hb hc hd)

private theorem polyEndsRaw {p : Bits → RawPath} {r : Bits → RawPoint}
    (hp : PolyPath p) (hr : PolyPoint r) : IsPolyTime (fun x => endsRaw (p x) (r x)) :=
  IsPolyTime.combine Bool.and (polyNotB (polyEqualRaw hr hp.1)) (polyNotB (polyEqualRaw hr hp.2.2))

private theorem polyInsideRaw {p q : Bits → RawPath} {a b c d : Bits → RawPoint}
    (hp : PolyPath p) (hq : PolyPath q)
    (ha : PolyPoint a) (hb : PolyPoint b) (hc : PolyPoint c) (hd : PolyPoint d) :
    IsPolyTime (fun x => insideRaw (p x) (q x) (a x) (b x) (c x) (d x)) := by
  have hs := polyRawLower ha hb hc hd
  have ht := polyRawUpper ha hb hc hd
  exact IsPolyTime.combine Bool.and (polyBoxRaw hs ht)
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or (polyNatLt hs.1 ht.1) (polyNatLt hs.2 ht.2))
      (IsPolyTime.combine Bool.and (polyEndsRaw hp hs) (polyEndsRaw hq hs)))

private theorem polyLegPairs {test : Bits → RawPoint → RawPoint → RawPoint → RawPoint → Bool}
    {p q : Bits → RawPath} (hp : PolyPath p) (hq : PolyPath q)
    (h : ∀ {a b c d : Bits → RawPoint}, PolyPoint a → PolyPoint b → PolyPoint c → PolyPoint d →
      IsPolyTime (fun x => test x (a x) (b x) (c x) (d x))) :
    IsPolyTime (fun x => legPairs (test x) (p x) (q x)) :=
  IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or (h hp.1 hp.2.1 hq.1 hq.2.1) (h hp.1 hp.2.1 hq.2.1 hq.2.2))
      (h hp.2.1 hp.2.2 hq.1 hq.2.1)) (h hp.2.1 hp.2.2 hq.2.1 hq.2.2)

private abbrev Certificate := ℕ × List ℕ × List Record

private def idEq (x y : Bits) : Bool := decide (decodeNat x = decodeNat y)
private def idLt (x y : Bits) : Bool := decide (decodeNat x < decodeNat y)

private def sameId (u r : Bits) : Bool := idEq u (firstFrame r)

private def edgeOK (c e : Bits) : Bool :=
  let p := pointFields e
  let n := firstFrame c
  let rs := afterFrame c
  idLt p.1 n && idLt p.2 n && !idEq p.1 p.2 && anyF sameId p.1 rs && anyF sameId p.2 rs

private def edgeMatch (uv e : Bits) : Bool :=
  let p := pointFields uv
  let q := pointFields e
  equalRaw p q || equalRaw (p.2, p.1) q

private def samePath (p q : RawPath) : Bool :=
  equalRaw p.1 q.1 && equalRaw p.2.1 q.2.1 && equalRaw p.2.2 q.2.2

private theorem samePath_iff (p q : RawPath) :
    samePath p q = true ↔ pathValue p = pathValue q := by
  simp only [samePath, Bool.and_eq_true, equalRaw_iff, pathValue, Prod.mk.injEq]
  tauto

private def pairOK (c s : Bits) : Bool :=
  let r := firstFrame c
  let es := afterFrame c
  let p := pathFields (afterFrame r)
  let q := pathFields (afterFrame s)
  if idEq (firstFrame r) (firstFrame s) then samePath p q
  else !legPairs (insideRaw p q) p q &&
    (anyF edgeMatch (delimit (firstFrame r) ++ firstFrame s) es == legPairs hitRaw p q)

private def indexedPair (c k : Bits) : Bool :=
  let j := firstFrame c
  let es := afterFrame c
  let a := pointFields (frameAt j es)
  let b := pointFields (frameAt k es)
  idEq j k || !(equalRaw a b || equalRaw (a.2, a.1) b)

-- The index list must increase up to a sentinel equal to the number of edges.
private def increasingRaw (m js : Bits) : Bool :=
  js.isEmpty || all2 (fun _ => idLt) [] js (afterFrame js ++ delimit m)

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := afterFrame x
  let m := firstFrame w
  let js := firstFrame (afterFrame w)
  let ps := afterFrame (afterFrame w)
  frameCountEq m es && frameCountEq m js && increasingRaw m js &&
    allF (fun c j => allF indexedPair (delimit j ++ firstFrame c) (afterFrame c))
      (delimit es ++ js) js &&
    allF edgeOK (delimit n ++ ps) es &&
    allF (fun _ r => validRaw (pathFields (afterFrame r))) [] ps &&
    allF (fun c r => allF pairOK (delimit r ++ firstFrame c) (afterFrame c))
      (delimit es ++ ps) ps

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BOneCPGRecognitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyCheckRaw {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime (fun s => checkRaw (X s) (W s)) := by
  let f := polyFirstFrame
  let a := polyAfterFrame
  let and := @IsPolyTime.combine Bool.and
  let or := @IsPolyTime.combine Bool.or
  have hn := hX.comp f
  have he := hX.comp a
  have hm := hW.comp f
  have hj := (hW.comp a).comp f
  have hp := (hW.comp a).comp a
  have hId : IsPolyTime (fun s => sameId (firstFrame s) (afterFrame s)) :=
    polyNatEq f (a.comp f)
  have hEdge : IsPolyTime (fun s => edgeOK (firstFrame s) (afterFrame s)) :=
    and (and (and (and (polyNatLt (a.comp f) (f.comp f))
      (polyNatLt (a.comp a) (f.comp f))) (polyNotB (polyNatEq (a.comp f) (a.comp a))))
      (polyAnyF hId (a.comp f) (f.comp a))) (polyAnyF hId (a.comp a) (f.comp a))
  have hMatch : IsPolyTime (fun s => edgeMatch (firstFrame s) (afterFrame s)) := by
    have hQ := polyPointFields a
    exact or (polyEqualRaw (polyPointFields f) hQ) (polyEqualRaw ⟨f.comp a, f.comp f⟩ hQ)
  have hPair : IsPolyTime (fun s => pairOK (firstFrame s) (afterFrame s)) := by
    have hR := f.comp f
    have hU := hR.comp f
    have hV := a.comp f
    have hP := polyPathFields (hR.comp a)
    have hQ := polyPathFields (a.comp a)
    exact polyIteB (polyNatEq hU hV)
      (and (and (polyEqualRaw hP.1 hQ.1) (polyEqualRaw hP.2.1 hQ.2.1))
        (polyEqualRaw hP.2.2 hQ.2.2))
      (and (polyNotB (polyLegPairs (test := fun s => insideRaw
        (pathFields (afterFrame (firstFrame (firstFrame s))))
        (pathFields (afterFrame (afterFrame s))))
          hP hQ (polyInsideRaw hP hQ)))
        (IsPolyTime.combine (· == ·) (polyAnyF hMatch (polyPack hU hV) (f.comp a))
          (polyLegPairs (test := fun _ => hitRaw) hP hQ polyHitRaw)))
  have hRow : IsPolyTime (fun s =>
      allF pairOK (delimit (afterFrame s) ++ firstFrame (firstFrame s))
        (afterFrame (firstFrame s))) :=
    polyAllF hPair (polyPack a (f.comp f)) (f.comp a)
  have hIndex : IsPolyTime (fun s => indexedPair (firstFrame s) (afterFrame s)) := by
    have hJ := f.comp f
    have hE := f.comp a
    have hA := polyFrameAt hJ hE
    have hB := polyPointFields (polyFrameAt a hE)
    exact or (polyNatEq hJ a) (polyNotB (or (polyEqualRaw (polyPointFields hA) hB)
      (polyEqualRaw ⟨hA.comp a, hA.comp f⟩ hB)))
  have hIdxRow : IsPolyTime (fun s =>
      allF indexedPair (delimit (afterFrame s) ++ firstFrame (firstFrame s))
        (afterFrame (firstFrame s))) :=
    polyAllF hIndex (polyPack a (f.comp f)) (f.comp a)
  have hInc := or (hj.comp polyIsEmpty)
    (polyAll2 (P := fun _ => idLt) (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hj
      (polyAppend (hj.comp a) (hm.comp polyDelimit)))
  exact and (and (and (and (and (and (polyFrameCountEq hm he) (polyFrameCountEq hm hj)) hInc)
    (polyAllF hIdxRow (polyPack he hj) hj)) (polyAllF hEdge (polyPack hn hp) he))
    (polyAllF (P := fun _ r => validRaw (pathFields (afterFrame r)))
      (polyValidRaw (polyPathFields (a.comp a))) (polyConst []) hp))
    (polyAllF hRow (polyPack he hp) hp)

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpt := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_list hpt)
  have hpath := polyDecodable_prod hpt (polyDecodable_prod hpt hpt)
  have hc := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpath)))
  have h := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem coversRaw_iff {rs u : Bits} {ps : List Record}
    (hs : bitDecode rs = some ps) :
    anyF sameId u rs = true ↔ covers ps (decodeNat u) := by
  rw [anyF_decode hs (Q := fun r => decide (r.1 = decodeNat u))]
  · simp [List.any_eq_true, covers]
  · intro b r h
    simp [sameId, idEq, value_nat (decode_pair_fields h).1, eq_comm]

private theorem edgeOK_iff {e rs n : Bits} {a : Point} {ps : List Record}
    (he : bitDecode e = some a) (hs : bitDecode rs = some ps) :
    edgeOK (delimit n ++ rs) e = true ↔
      (a.1 < decodeNat n ∧ a.2 < decodeNat n ∧ a.1 ≠ a.2) ∧ covers ps a.1 ∧ covers ps a.2 := by
  have h₁ : decodeNat (pointFields e).1 = a.1 := congrArg Prod.fst (pointValue_fields he)
  have h₂ : decodeNat (pointFields e).2 = a.2 := congrArg Prod.snd (pointValue_fields he)
  simp only [edgeOK, firstFrame_delimit, afterFrame_delimit, idLt, idEq, Bool.and_eq_true,
    not_bool_true, decide_eq_true_eq, coversRaw_iff hs, h₁, h₂]
  tauto

private theorem edgeBetweenRaw_iff {es u v : Bits} {E : List Point}
    (he : bitDecode es = some E) :
    anyF edgeMatch (delimit u ++ v) es = true ↔ edgeBetween E (decodeNat u) (decodeNat v) := by
  rw [anyF_decode he (Q := fun e => decide (e = (decodeNat u, decodeNat v) ∨
    e = (decodeNat v, decodeNat u)))]
  · simp only [List.any_eq_true, decide_eq_true_eq, edgeBetween]
    constructor
    · rintro ⟨e, hm, rfl | rfl⟩
      · exact Or.inl hm
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact ⟨_, hm, Or.inl rfl⟩
      · exact ⟨_, hm, Or.inr rfl⟩
  · intro t e ht
    apply Bool.eq_iff_iff.mpr
    simp only [edgeMatch, Bool.or_eq_true, equalRaw_iff, pointValue_fields ht, decide_eq_true_eq]
    simp only [pointFields, pointValue, firstFrame_delimit, afterFrame_delimit]
    exact or_congr eq_comm eq_comm

private theorem pairOK_iff {es r s : Bits} {E : List Point} {R S : Record}
    (he : bitDecode es = some E) (hr : bitDecode r = some R) (hs : bitDecode s = some S) :
    pairOK (delimit r ++ es) s = true ↔ (R.1 = S.1 → R.2 = S.2) ∧
      (R.1 ≠ S.1 → ¬ interiorContact R.2 S.2 ∧ (edgeBetween E R.1 S.1 ↔ contacts R.2 S.2)) := by
  have hR := decode_pair_fields hr
  have hS := decode_pair_fields hs
  simp only [pairOK, firstFrame_delimit, afterFrame_delimit, idEq, value_nat hR.1, value_nat hS.1]
  by_cases h : R.1 = S.1
  · simp [h, samePath_iff, pathValue_fields hR.2, pathValue_fields hS.2]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, not_bool_true,
      interiorRaw_iff, beq_iff_eq, false_implies, true_and]
    rw [Bool.eq_iff_iff, edgeBetweenRaw_iff he, contactRaw_iff, value_nat hR.1, value_nat hS.1,
      pathValue_fields hR.2, pathValue_fields hS.2]
    exact ⟨fun h' _ => h', fun h' => h' h⟩

private theorem decodedIndexTail {js m : Bits} {J : List ℕ}
    (hj : bitDecode js = some J) (hne : J ≠ []) :
    bitDecode (afterFrame js ++ delimit m) = some (J.tail ++ [decodeNat m]) := by
  change (undelimitBlocks js).bind (List.mapM bitDecode) = some J at hj
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hj
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => exact False.elim (hne (Option.some.inj hm).symm)
  | cons b bs =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit] at ⊢
    have ht : (bs.mapM (bitDecode (α := ℕ))) = some J.tail := by
      cases ht : bs.mapM (bitDecode (α := ℕ)) with
      | none => simp [List.mapM_cons, ht] at hm
      | some zs =>
        simp only [List.mapM_cons, ht] at hm
        change some (decodeNat b :: zs) = some J at hm
        rw [← Option.some.inj hm]
        rfl
    have happ : (bs.map delimit).flatten ++ delimit m =
        ((bs ++ [m]).map delimit).flatten := by
      simp
    change (undelimitBlocks ((bs.map delimit).flatten ++ delimit m)).bind (List.mapM bitDecode) = _
    rw [happ, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, ht]
    rfl

private theorem strictChain (m : ℕ) (js : List ℕ) :
    (∀ p ∈ js.zip (js.tail ++ [m]), p.1 < p.2) ↔ (js ++ [m]).Pairwise (· < ·) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    cases js with
    | nil => simp
    | cons k ks =>
      change (∀ p ∈ (j, k) :: (k :: ks).zip (ks ++ [m]), p.1 < p.2) ↔ _
      simp only [List.forall_mem_cons, List.cons_append, List.pairwise_cons] at ⊢
      have hi := ih
      change (∀ p ∈ (k :: ks).zip (ks ++ [m]), p.1 < p.2) ↔
        (k :: ks ++ [m]).Pairwise (· < ·) at hi
      rw [hi]
      constructor
      · rintro ⟨hjk, hks⟩
        exact ⟨⟨hjk, fun a ha => hjk.trans ((List.pairwise_cons.mp hks).1 a ha)⟩,
          (List.pairwise_cons.mp hks).1,
          (List.pairwise_cons.mp hks).2⟩
      · rintro ⟨hj, hk, ht⟩
        exact ⟨hj.1, List.pairwise_cons.mpr ⟨hk, ht⟩⟩

private theorem increasingRaw_iff {js m : Bits} {J : List ℕ}
    (hj : bitDecode js = some J) :
    increasingRaw m js = true ↔ (J ++ [decodeNat m]).Pairwise (· < ·) := by
  by_cases hJ : J = []
  · subst J
    change (undelimitBlocks js).bind (List.mapM bitDecode) = some ([] : List ℕ) at hj
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hj
    have hlen := length_eq_of_mapM_eq_some bitDecode hm
    have hnil : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    rw [blocks_decode_sound hb, hnil]
    simp [increasingRaw]
  · have hjne : js ≠ [] := by
      rintro rfl
      exact hJ (Option.some.inj hj).symm
    rw [increasingRaw, all2_decode hj (decodedIndexTail hj hJ)
      (Q := fun a b : ℕ => decide (a < b))]
    · have hraw : js.isEmpty = false := by
        cases js with
        | nil => exact (hjne rfl).elim
        | cons => rfl
      have hlen : J.length = (J.tail ++ [decodeNat m]).length := by
        have hpos := List.length_pos_iff.mpr hJ
        simp only [List.length_append, List.length_tail, List.length_cons, List.length_nil]
        omega
      simpa only [hraw, Bool.false_or, hlen, decide_true, Bool.true_and, Bool.and_eq_true,
        List.all_eq_true, decide_eq_true_eq] using (strictChain (decodeNat m) J)
    · intro a b A B ha hb
      simp [idLt, value_nat ha, value_nat hb]

private theorem indices {js : List ℕ} {m : ℕ} (hlen : js.length = m)
    (hs : (js ++ [m]).Pairwise (· < ·)) (j : ℕ) : j ∈ js ↔ j < m := by
  obtain ⟨hp, -, hl⟩ := List.pairwise_append.mp hs
  have hsub : js.toFinset ⊆ Finset.range m := by
    intro a ha
    exact Finset.mem_range.mpr (hl a (List.mem_toFinset.mp ha) m (by simp))
  have hn : js.Nodup := hp.imp Nat.ne_of_lt
  have hc : js.toFinset.card = m := by simpa [List.toFinset_card_of_nodup hn] using hlen
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hc])
  rw [← List.mem_toFinset, heq, Finset.mem_range]

private theorem indexedPair_iff {es j k : Bits} {E : List Point}
    (he : bitDecode es = some E) (hj : decodeNat j < E.length) (hk : decodeNat k < E.length) :
    indexedPair (delimit j ++ es) k = true ↔
      (decodeNat j ≠ decodeNat k → E[decodeNat j] ≠ E[decodeNat k] ∧
        (E[decodeNat j].2, E[decodeNat j].1) ≠ E[decodeNat k]) := by
  have ha := pointValue_fields (frameAt_decode he hj)
  have hb := pointValue_fields (frameAt_decode he hk)
  have hc : pointValue ((pointFields (frameAt j es)).2, (pointFields (frameAt j es)).1) =
      (E[decodeNat j].2, E[decodeNat j].1) :=
    Prod.ext (congrArg Prod.snd ha) (congrArg Prod.fst ha)
  simp only [indexedPair, firstFrame_delimit, afterFrame_delimit, idEq, Bool.or_eq_true,
    decide_eq_true_eq, not_bool_true, equalRaw_iff, ha, hb, hc, ne_eq]
  tauto

private theorem allF_true_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (hPQ : ∀ b a, a ∈ as → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  simp only [allF, hb, List.all_eq_true]
  clear hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hm
  induction hf with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.forall_mem_cons] at ⊢
    exact and_congr (hPQ _ _ List.mem_cons_self hab)
      (ih (fun b a ha he => hPQ b a (List.mem_cons_of_mem _ ha) he))

private theorem indexedOK_iff {E : List Point} {J : List ℕ} {es js : Bits}
    (he : bitDecode es = some E) (hj : bitDecode js = some J)
    (hidx : ∀ j, j ∈ J ↔ j < E.length) :
    allF (fun c j => allF indexedPair (delimit j ++ firstFrame c) (afterFrame c))
      (delimit es ++ js) js = true ↔
      ∀ j k : Fin E.length, j ≠ k → E[j.val] ≠ E[k.val] ∧ (E[j.val].2, E[j.val].1) ≠ E[k.val] := by
  let Q (j k : ℕ) : Prop := ∀ (hj : j < E.length) (hk : k < E.length),
    j ≠ k → E[j] ≠ E[k] ∧ (E[j].2, E[j].1) ≠ E[k]
  have row (a : Bits) (j : ℕ) (hJ : j ∈ J) (ha : bitDecode a = some j) :
      allF indexedPair (delimit a ++ es) js = true ↔ ∀ k ∈ J, Q j k := by
    apply allF_true_iff hj
    intro b k hk hb
    have ej := value_nat ha
    have ek := value_nat hb
    have hj' : decodeNat a < E.length := ej ▸ (hidx _).mp hJ
    have hk' : decodeNat b < E.length := ek ▸ (hidx _).mp hk
    rw [indexedPair_iff he hj' hk']
    subst j k
    exact ⟨fun h _ _ => h, fun h => h hj' hk'⟩
  rw [allF_true_iff hj (Q := fun j => ∀ k ∈ J, Q j k)]
  · constructor
    · intro h j k hne
      exact h j.val ((hidx _).2 j.isLt) k.val ((hidx _).2 k.isLt)
        j.isLt k.isLt (fun e => hne (Fin.ext e))
    · intro h j _ k _ hj' hk' hne
      exact h ⟨j, hj'⟩ ⟨k, hk'⟩ (fun e => hne (congrArg Fin.val e))
  · intro a j hJ ha
    simpa using row a j hJ ha

private theorem wellFormed_of_indexed (i : BOneCPGRecognitionInstance)
    (h : ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2)
    (hidx : ∀ j k : Fin i.2.length, j ≠ k →
      i.2[j.val] ≠ i.2[k.val] ∧ (i.2[j.val].2, i.2[j.val].1) ≠ i.2[k.val]) :
    WellFormed i := by
  refine ⟨List.nodup_iff_injective_get.mpr (fun j k he => ?_), fun e he => ?_⟩
  · by_contra hne
    exact (hidx j k hne).1 he
  · obtain ⟨h₁, h₂, h₃⟩ := h e he
    refine ⟨h₁, h₂, h₃, fun hr => ?_⟩
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp he
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hr
    have hn : (⟨j, hj⟩ : Fin i.2.length) ≠ ⟨k, hk⟩ := by
      intro h'
      have h := congrArg Fin.val h'
      dsimp at h
      subst k
      exact h₃ (congrArg Prod.fst (ej.symm.trans ek))
    exact (hidx ⟨j, hj⟩ ⟨k, hk⟩ hn).2 (by rw [ej, ek])

private theorem indexed_of_wellFormed {i : BOneCPGRecognitionInstance} (h : WellFormed i)
    (j k : Fin i.2.length) (hne : j ≠ k) :
    i.2[j.val] ≠ i.2[k.val] ∧ (i.2[j.val].2, i.2[j.val].1) ≠ i.2[k.val] := by
  exact ⟨fun he => hne (List.nodup_iff_injective_get.mp h.1 he), fun he =>
    (h.2 _ (List.getElem_mem j.isLt)).2.2.2 (he.symm ▸ List.getElem_mem k.isLt)⟩

private theorem checkRaw_iff {x w : Bits} {i : BOneCPGRecognitionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ i.2.length = c.1 ∧ c.2.1.length = c.1 ∧
      (c.2.1 ++ [c.1]).Pairwise (· < ·) ∧ WellFormed i ∧ pathsOK i.2 c.2.2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨m, J, P⟩ := c
  have hX := decode_pair_fields hx
  have hW := decode_pair_fields hw
  have hW' := decode_pair_fields hW.2
  let es := afterFrame x
  let js := firstFrame (afterFrame w)
  let ps := afterFrame (afterFrame w)
  have he : bitDecode es = some E := hX.2
  have hj : bitDecode js = some J := hW'.1
  have hp : bitDecode ps = some P := hW'.2
  have edge : allF edgeOK (delimit (firstFrame x) ++ ps) es = true ↔
      ∀ e ∈ E, (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧ covers P e.1 ∧ covers P e.2 := by
    apply allF_true_iff he
    intro b e _ hb
    simpa only [value_nat hX.1] using edgeOK_iff (n := firstFrame x) hb hp
  have valid : allF (fun _ r => validRaw (pathFields (afterFrame r))) [] ps = true ↔
      ∀ p ∈ P, IsOneBendPath p.2 := by
    apply allF_true_iff hp
    intro b r _ hb
    rw [validRaw_iff, pathValue_fields (decode_pair_fields hb).2]
  have row (b : Bits) (r : Record) (hb : bitDecode b = some r) :
      allF pairOK (delimit b ++ es) ps = true ↔
      ∀ s ∈ P, (r.1 = s.1 → r.2 = s.2) ∧
        (r.1 ≠ s.1 → ¬ interiorContact r.2 s.2 ∧ (edgeBetween E r.1 s.1 ↔ contacts r.2 s.2)) := by
    apply allF_true_iff hp
    intro u s _ hu
    exact pairOK_iff he hb hu
  have pairs : allF (fun c r => allF pairOK (delimit r ++ firstFrame c) (afterFrame c))
      (delimit es ++ ps) ps = true ↔
      ∀ r ∈ P, ∀ s ∈ P, (r.1 = s.1 → r.2 = s.2) ∧
        (r.1 ≠ s.1 → ¬ interiorContact r.2 s.2 ∧ (edgeBetween E r.1 s.1 ↔ contacts r.2 s.2)) := by
    apply allF_true_iff hp
    intro b r _ hb
    simpa only [firstFrame_delimit, afterFrame_delimit] using row b r hb
  change (frameCountEq (firstFrame w) es && frameCountEq (firstFrame w) js &&
    increasingRaw (firstFrame w) js &&
    allF (fun c j => allF indexedPair (delimit j ++ firstFrame c) (afterFrame c))
      (delimit es ++ js) js && allF edgeOK (delimit (firstFrame x) ++ ps) es &&
    allF (fun _ r => validRaw (pathFields (afterFrame r))) [] ps &&
    allF (fun c r => allF pairOK (delimit r ++ firstFrame c) (afterFrame c))
      (delimit es ++ ps) ps) = true ↔ _
  simp only [Bool.and_eq_true, frameCountEq_decode he, frameCountEq_decode hj, increasingRaw_iff hj,
    decide_eq_true_eq, value_nat hW.1, edge, valid, pairs]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hE, hJ⟩, hinc⟩, hpair⟩, hedges⟩, hpath⟩, hpairs⟩
    have hidx (j : ℕ) : j ∈ J ↔ j < E.length := hE ▸ indices hJ hinc j
    exact ⟨hE, hJ, hinc, wellFormed_of_indexed (n, E) (fun e h => (hedges e h).1)
      ((indexedOK_iff he hj hidx).1 hpair), fun e h => (hedges e h).2, hpath, hpairs⟩
  · rintro ⟨hE, hJ, hinc, hForm, hCover, hPath, hPairs⟩
    have hidx (j : ℕ) : j ∈ J ↔ j < E.length := hE ▸ indices hJ hinc j
    refine ⟨⟨⟨⟨⟨⟨hE, hJ⟩, hinc⟩, (indexedOK_iff he hj hidx).2
      (indexed_of_wellFormed hForm)⟩, ?_⟩, hPath⟩, hPairs⟩
    intro e he
    have h := hForm.2 e he
    exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, hCover e he⟩

private theorem size_le_succ (n : ℕ) : n.size ≤ n + 1 := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem prod_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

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
  obtain ⟨u, a, c, b⟩ := r
  dsimp only at hv ha hc hb
  simp only [prod_length, BinaryNatEncoding.length_bitEncode] at ⊢
  -- Keep the encodings of the points grouped.
  change 2 * u.size + 1 + (2 * (bitEncode a).length + 1 +
    (2 * (bitEncode c).length + 1 + (bitEncode b).length)) ≤ _
  omega

private theorem records_length (P : List Record) (B : ℕ)
    (h : ∀ r ∈ P, r.1.size ≤ B ∧ ∀ a ∈ nodes r.2, a.1.size ≤ B ∧ a.2.size ≤ B) :
    (bitEncode P).length ≤ P.length * (34 * B + 17) := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons r ps ih =>
    have hr := h r (by simp)
    have hl := record_length r B hr.1 hr.2
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    change (delimit (bitEncode r) ++ bitEncode ps).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

-- Bound vertex labels by the bit size of the vertex count and coordinates by the edge count.
private theorem short_certificate {x : Bits} {i : BOneCPGRecognitionInstance} {P : List Record}
    (hx : bitDecode x = some i) (hP : P.length = 2 * i.2.length)
    (h : ∀ r ∈ P, r.1 < i.1 ∧ ∀ a ∈ nodes r.2, a.1 ≤ 6 * i.2.length ∧ a.2 ≤ 6 * i.2.length) :
    (bitEncode (i.2.length, List.range i.2.length, P)).length ≤ 500 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨p, es, rfl, hn, he⟩ := decoded_pair_parts hx
  let L := (delimit p ++ es).length + 1
  let m := E.length
  change P.length = 2 * m at hP
  have hm : m + 1 ≤ L := by
    have := decoded_list_length_le he
    simp only [L, m, List.length_append, length_delimit]
    omega
  have hL : 1 ≤ L := by omega
  have hnsize : n.size ≤ L := by
    have hN := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, value_nat hn] at hN
    simp only [L, List.length_append, length_delimit]
    omega
  have hmSize := (size_le_succ m).trans hm
  have hcoords (a : ℕ) (ha : a ≤ 6 * m) : a.size ≤ 6 * L :=
    (size_le_succ a).trans (by omega)
  have hp := records_length P (6 * L) (fun r hr => by
    obtain ⟨hu, hp⟩ := h r hr
    exact ⟨(Nat.size_le_size hu.le).trans (hnsize.trans (by omega)), fun a ha =>
      ⟨hcoords _ (hp a ha).1, hcoords _ (hp a ha).2⟩⟩)
  have hp' : (bitEncode P).length ≤ (2 * L) * (221 * L) :=
    hp.trans (Nat.mul_le_mul (hP.le.trans (by omega))
      (by omega))
  have hj := bounded_nat_list_encode_length_le (List.range m) m (by simp)
    (fun _ => List.mem_range.mp)
  have hj' : (bitEncode (List.range m)).length ≤ L * (3 * L) :=
    hj.trans (Nat.mul_le_mul (by omega) (by omega))
  change (bitEncode (m, List.range m, P)).length ≤ 500 * L ^ 2
  rw [prod_length, prod_length, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_left L hL]

private theorem accepts_iff (x : Bits) :
    bOneCPGRecognitionDec x ↔
      ∃ w : Bits, w.length ≤ 500 * (x.length + 1) ^ 2 ∧ verify (x, w) := by
  classical
  cases hx : bitDecode (α := BOneCPGRecognitionInstance) x with
  | none => simp [bOneCPGRecognitionDec, hx, verify]
  | some i =>
    simp only [bOneCPGRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hForm, hFeasible⟩
      obtain ⟨P, hPaths, hlen, hcoords⟩ := paths_complete hForm hFeasible
      let c : Certificate := (i.2.length, List.range i.2.length, P)
      have hc := bitDecode_bitEncode c
      refine ⟨bitEncode c, short_certificate hx hlen hcoords, ?_⟩
      simp only [verify, hx, hc, Option.isSome_some, Bool.and_self, Bool.true_and]
      apply (checkRaw_iff hx hc).mpr
      refine ⟨rfl, List.length_range, ?_, hForm, hPaths⟩
      change (List.range i.2.length ++ [i.2.length]).Pairwise (· < ·)
      rw [← List.range_succ]
      exact List.pairwise_lt_range
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at hw
      | some c =>
        simp only [verify, hx, hc, Option.isSome_some, Bool.and_self, Bool.true_and] at hw
        have h := (checkRaw_iff hx hc).mp hw
        exact ⟨h.2.2.2.1, paths_sound h.2.2.2.2⟩

end Helpers

/-- **`B₁`-CPG GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bOneCPGRecognition_mem_NP :
    bOneCPGRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 500 * (Polynomial.X + 1) ^ 2, verify, polyVerify, ?_⟩
  intro x
  simpa using accepts_iff x

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
