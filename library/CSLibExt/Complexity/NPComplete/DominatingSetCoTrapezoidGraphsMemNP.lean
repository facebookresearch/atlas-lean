/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET on co-trapezoid graphs belongs to NP

The certificate consists of the sparse domination witness and a table of trapezoids for
edge endpoints. Each row gives a vertex label and four natural-number coordinates for the
two closed sides of the trapezoid. Isolated vertices need no rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open BitstringEncoding ComplexityTheory

/-! ### Intersections, including degenerate sides and crossings between the two lines -/

private theorem cross {S T : Set (ℝ × ℝ)} (hs : Convex ℝ S) (ht : Convex ℝ T)
    {a b c d y z : ℝ} (ha : (a, y) ∈ S) (hb : (b, y) ∈ T)
    (hc : (c, z) ∈ S) (hd : (d, z) ∈ T) (hab : a ≤ b) (hdc : d ≤ c) : (S ∩ T).Nonempty := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := Icc_subset_segment
    (show (0 : ℝ) ∈ Set.Icc (a - b) (c - d) from ⟨sub_nonpos.mpr hab, sub_nonneg.mpr hdc⟩)
  refine ⟨_, hs ha hc hu hv huv, ?_⟩
  convert ht hb hd hu hv huv using 1
  ext
  · change u * a + v * c = u * b + v * d
    change u * (a - b) + v * (c - d) = 0 at he
    linarith
  · rfl

private theorem bounds {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    trapezoid a b c d ⊆ {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      p.2 * a + (1 - p.2) * c ≤ p.1 ∧ p.1 ≤ p.2 * b + (1 - p.2) * d} := by
  apply convexHull_min
  · simp [Set.insert_subset_iff, hab, hcd]
  rintro p ⟨hp, hp₁, hp₂⟩ q ⟨hq, hq₁, hq₂⟩ u v hu hv huv
  refine ⟨convex_Icc _ _ hp hq hu hv huv, ?_, ?_⟩
  · change (u * p.2 + v * q.2) * a + (1 - (u * p.2 + v * q.2)) * c ≤ u * p.1 + v * q.1
    linarith only [mul_le_mul_of_nonneg_left hp₁ hu, mul_le_mul_of_nonneg_left hq₁ hv,
      congrArg (· * c) huv]
  · change u * p.1 + v * q.1 ≤ (u * p.2 + v * q.2) * b + (1 - (u * p.2 + v * q.2)) * d
    linarith only [mul_le_mul_of_nonneg_left hp₂ hu, mul_le_mul_of_nonneg_left hq₂ hv,
      congrArg (· * d) huv]

private theorem gap {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hgh : g ≤ h) (ht : b < e) (hb : d < g) :
    ¬ (trapezoid a b c d ∩ trapezoid e f g h).Nonempty := by
  rintro ⟨p, hp, hq⟩
  obtain ⟨⟨h₀, h₁⟩, -, hu⟩ := bounds hab hcd hp
  have hl := (bounds hef hgh hq).2.1
  rcases h₀.eq_or_lt with hz | hz
  · rw [← hz] at hu hl
    linarith
  exact (hu.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht hz)
    (mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr h₁)))).not_ge hl

private theorem separated_iff {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hgh : g ≤ h) : ¬ (trapezoid a b c d ∩ trapezoid e f g h).Nonempty ↔
      (b < e ∧ d < g) ∨ (f < a ∧ h < c) := by
  constructor
  · intro hn
    by_contra! hn'
    apply hn
    have side {a b c d e f g h : ℝ} (ht : f < a → c ≤ h) :
        ∃ x y z : ℝ, (x, z) ∈ trapezoid a b c d ∧ (y, z) ∈ trapezoid e f g h ∧ x ≤ y := by
      rcases le_or_gt a f with h₁ | h₁
      · exact ⟨a, f, 1, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), h₁⟩
      · exact ⟨c, h, 0, subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp), ht h₁⟩
    obtain ⟨_, _, _, hx, hy, hxy⟩ := side (b := b) (d := d) (e := e) (g := g) hn'.2
    obtain ⟨_, _, _, hu, hv, huv⟩ := side (b := f) (d := h) (e := a) (g := c) hn'.1
    exact cross (convex_convexHull ℝ _) (convex_convexHull ℝ _) hx hy hv hu hxy huv
  · rintro (⟨ht, hb⟩ | ⟨ht, hb⟩)
    · exact gap hab hcd hef hgh ht hb
    · rw [Set.inter_comm]
      exact gap hef hgh hab hcd ht hb

/-! ### A table for the nonisolated vertices -/

open DominatingSetGirthNineHX85K14Free
open DominatingSetPartialGrid (active active_card ends)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Sides := Edge × Edge
private abbrev Row := ℕ × Sides

private def Apart (p q : Sides) : Prop :=
  (p.1.2 < q.1.1 ∧ p.2.2 < q.2.1) ∨ (q.1.2 < p.1.1 ∧ q.2.2 < p.2.1)

private def Drawing (E : Edges) (D : List Row) : Prop :=
  (∀ e ∈ E, (∃ r ∈ D, r.1 = e.1) ∧ ∃ s ∈ D, s.1 = e.2) ∧
  ∀ r ∈ D, (r.2.1.1 ≤ r.2.1.2 ∧ r.2.2.1 ≤ r.2.2.2) ∧
    ∀ s ∈ D, r.1 ≠ s.1 → (Link E r.1 s.1 ↔ Apart r.2 s.2)

private theorem adj_iff {i : DominatingSetInstance} (u v : Fin i.1) :
    (Graph i).Adj u v ↔ Link i.2.1 u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff, Link]

-- An unlisted vertex has no incident edges. Its top side spans every listed top left endpoint.
private theorem Drawing.sound {i : DominatingSetInstance} {D : List Row} (hd : Drawing i.2.1 D) :
    IsTrapezoidGraph (Graph i)ᶜ := by
  let m := D.toFinset.sup fun r => r.2.1.1
  let wide : Sides := ((0, m), (0, 0))
  have place (v : Fin i.1) : ∃ p : Sides,
      (v.val, p) ∈ D ∨ ((¬ ∃ r ∈ D, r.1 = v.val) ∧ p = wide) := by
    by_cases h : ∃ r ∈ D, r.1 = v.val
    · obtain ⟨⟨x, p⟩, hr, e⟩ := h
      exact ⟨p, Or.inl (by simpa only [← show x = v.val from e] using hr)⟩
    · exact ⟨wide, Or.inr ⟨h, rfl⟩⟩
  choose p hp using place
  have valid (v) : ((p v).1.1 : ℝ) ≤ (p v).1.2 ∧ ((p v).2.1 : ℝ) ≤ (p v).2.2 := by
    rcases hp v with hv | ⟨-, hv⟩
    · exact ⟨Nat.cast_le.mpr (hd.2 _ hv).1.1, Nat.cast_le.mpr (hd.2 _ hv).1.2⟩
    · simp [hv, wide]
  have hm (v) : (p v).1.1 ≤ m := by
    rcases hp v with hv | ⟨-, hv⟩
    · exact Finset.le_sup (f := fun r : Row => r.2.1.1) (List.mem_toFinset.mpr hv)
    · simp [hv, wide]
  have listed (u v : Fin i.1) (he : (Graph i).Adj u v) : ∃ r ∈ D, r.1 = u.val := by
    rcases ((adj_iff u v).mp he).2 with h | h
    · exact (hd.1 _ h).1
    · exact (hd.1 _ h).2
  refine ⟨fun v => (p v).1.1, fun v => (p v).1.2, fun v => (p v).2.1, fun v => (p v).2.2,
    valid, fun u v huv => ?_⟩
  rw [SimpleGraph.compl_adj, and_iff_right huv, ← not_iff_not, not_not,
    separated_iff (valid u).1 (valid u).2 (valid v).1 (valid v).2]
  simp only [Nat.cast_lt]
  change (Graph i).Adj u v ↔ Apart (p u) (p v)
  rcases hp u with hu | ⟨hu, eu⟩
  · rcases hp v with hv | ⟨hv, ev⟩
    · exact (adj_iff u v).trans ((hd.2 _ hu).2 _ hv (mt Fin.ext huv))
    · simp [Apart, ev, wide, (hm u).not_gt, show ¬(Graph i).Adj u v from
        fun h => hv (listed _ _ h.symm)]
  · simp [Apart, eu, wide, (hm v).not_gt, mt (listed u v) hu]

-- Only comparisons of a left endpoint against a right endpoint matter, so count just
-- the left endpoints, with multiplicity. In particular, ties do not create gaps.
private noncomputable def rank {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :=
  (Finset.univ.filter fun v => a v ≤ x).card

private theorem rank_le {n : ℕ} (a : Fin n → ℝ) (u : Fin n) (y : ℝ) :
    rank a (a u) ≤ rank a y ↔ a u ≤ y := by
  have mono : Monotone (fun x => Finset.univ.filter fun v => a v ≤ x) :=
    fun _ _ h => Finset.monotone_filter_right _ fun _ _ hv => hv.trans h
  refine ⟨fun h => le_of_not_gt fun hy => h.not_gt (Finset.card_lt_card ?_),
    fun h => Finset.card_le_card (mono h)⟩
  exact (Finset.ssubset_iff_of_subset (mono hy.le)).mpr ⟨u, by simp, by simp [hy.not_ge]⟩

private theorem drawing {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (ht : IsTrapezoidGraph (Graph i)ᶜ) :
    ∃ D, Drawing i.2.1 D ∧ D.length ≤ 2 * i.2.1.length ∧ ∀ r ∈ D,
      r.1 ≤ i.1 ∧ r.2.1.1 ≤ i.1 ∧ r.2.1.2 ≤ i.1 ∧ r.2.2.1 ≤ i.1 ∧ r.2.2.2 ≤ i.1 := by
  obtain ⟨a, b, c, d, hv, ha⟩ := ht
  let row (v : Fin i.1) : Row := (v.val, (rank a (a v), rank a (b v)), rank c (c v), rank c (d v))
  let D := (active i).toList.map row
  have mem (v : Fin i.1) (h : v ∈ active i) : row v ∈ D :=
    List.mem_map_of_mem (Finset.mem_toList.mpr h)
  refine ⟨D, ⟨?_, ?_⟩, by simpa [D] using active_card i, ?_⟩
  · intro e he
    obtain ⟨hx, hy, -⟩ := hw.2 e he
    obtain ⟨hu, hw'⟩ := ends (i := i) (u := ⟨e.1, hx⟩) (v := ⟨e.2, hy⟩) he
    exact ⟨⟨_, mem _ hu, rfl⟩, _, mem _ hw', rfl⟩
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨⟨(rank_le a u _).mpr (hv u).1, (rank_le c u _).mpr (hv u).2⟩, ?_⟩
    intro s hs hne
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
    have huv : u ≠ v := mt (congrArg Fin.val) hne
    have h := ha u v huv
    rw [SimpleGraph.compl_adj, and_iff_right huv, adj_iff u v] at h
    have h' := not_congr h
    rw [not_not, separated_iff (hv u).1 (hv u).2 (hv v).1 (hv v).2] at h'
    simpa only [row, Apart, lt_iff_not_ge, rank_le] using h'
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    have small (f : Fin i.1 → ℝ) (x) : rank f x ≤ i.1 := by
      simpa [rank] using (Finset.card_filter_le Finset.univ (fun v => f v ≤ x))
    exact ⟨v.isLt.le, small _ _, small _ _, small _ _, small _ _⟩

/-! ### The decoded certificate test -/

private abbrev Cert := Edges × List Row

private def Accept (i : DominatingSetInstance) (w : Cert) : Prop :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ Covers i w.1 ∧ Drawing i.2.1 w.2

private theorem testDrawing {X : Type} [BitstringEncoding X] {E : X → Edges} {D : X → List Row}
    (he : Reads E) (hd : Reads D) : Test (fun x => Drawing (E x) (D x)) := by
  have testImp {Y : Type} [BitstringEncoding Y] {P Q : Y → Prop} (h : Test P) (k : Test Q) :
      Test (fun y => P y → Q y) := by simpa only [imp_iff_not_or] using h.neg.either k
  have testIff {Y : Type} [BitstringEncoding Y] {P Q : Y → Prop} (h : Test P) (k : Test Q) :
      Test (fun y => P y ↔ Q y) := by
    simpa only [iff_iff_implies_and_implies] using (testImp h k).both (testImp k h)
  unfold Drawing Apart
  simp only [ne_eq, ← not_lt]
  repeat' first
    | apply Reads.link
    | apply Test.both
    | apply Test.either
    | apply Test.neg
    | apply testImp
    | apply testIff
    | apply Reads.allEntries
    | apply Reads.someEntry
    | apply Reads.eq
    | apply Reads.lt
    | exact he
    | exact he.weaken.weaken
    | exact hd
    | apply Reads.weaken
    | apply Reads.fst
    | apply Reads.snd
    | exact readsId

private theorem testAccept : Test (fun z : DominatingSetInstance × Cert => Accept z.1 z.2) := by
  have i := (readsId (X := DominatingSetInstance × Cert)).fst
  have w := (readsId (X := DominatingSetInstance × Cert)).snd
  refine (testSimple i.fst i.snd.fst).both (((readsConst 0).lt i.snd.snd).both
    (Test.both ?_ (Test.both ?_ (testDrawing i.snd.fst w.snd))))
  · simpa only [not_lt] using (i.fst.lt i.snd.snd).neg
  · obtain ⟨f, hf, ef⟩ := i.pair w.fst
    obtain ⟨t, ht, et⟩ := testCovers
    exact ⟨_, hf.comp ht, fun s z hz => et _ _ (ef s z hz)⟩

private theorem sound {i : DominatingSetInstance} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ DominatingSetFeasible i :=
  ⟨⟨h.1, Drawing.sound h.2.2.2.2, h.2.1, h.2.2.1⟩, covers_sound h.2.2.2.1⟩

private theorem complete {x : Bits} {i : DominatingSetInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DominatingSetFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 80 * (x.length + 1) ^ 2 ∧ Accept i w := by
  obtain ⟨c, hc⟩ := covers_complete hf
  obtain ⟨D, hd, hl, hr⟩ := drawing hw.1 hw.2.1
  refine ⟨(c, D), ?_, hw.1, hw.2.2.1, hw.2.2.2, hc, hd⟩
  have hn : i.1.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts (a := i.1) hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega
  have small {a : ℕ} (h : a ≤ i.1) := (Nat.size_le_size h).trans hn
  have hD := MinimumEquivalentDigraph.length_encode_list_le D (11 * x.length + 5) (by
    intro r h
    obtain ⟨hv, ha, hb, hl', hr'⟩ := hr r h
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    have := small hv
    have := small ha
    have := small hb
    have := small hl'
    have := small hr'
    omega)
  have hm := decoded_middle_list_length_le (bs := i.2.1) hx
  have bound := hD.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left _ hm)))
  change (delimit (bitEncode c) ++ bitEncode D).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [covers_length hx hc]

/-- **DOMINATING SET for co-trapezoid graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetCoTrapezoidGraphs_mem_NP :
    dominatingSetCoTrapezoidGraphsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, et⟩ := testAccept
  let verify (q : Bits × Bits) := (bitDecode (α := DominatingSetInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify, ?_, fun x => ?_⟩
  · have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have edges := polyDecodable_list pair
    have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
    have cert := polyDecodable_prod edges
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod pair pair)))
    have hu : IsPolyTime unframeBits := polyBlocks ..
    have X := polyFirstFrame.comp hu
    have W := polyAfterFrame.comp hu
    refine Complexity.KeyTheorems.PHCollapse.polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (inst _ X) (cert _ W)) ((polyPack X W).comp ht))
      fun ⟨x, w⟩ => ?_
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]
  · have check {w : Bits} {i : DominatingSetInstance} {c : Cert}
        (hi : bitDecode x = some i) (hc : bitDecode w = some c) :
        verify (x, w) = true ↔ Accept i c := by
      have h : bitDecode (delimit x ++ w) = some (i, c) := by
        rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
        simp only [Option.bind_some, hi, hc, Option.map_some]
      simpa only [verify, hi, hc, Option.isSome_some, Bool.true_and] using et _ _ h
    cases hx : bitDecode (α := DominatingSetInstance) x with
    | none => simp [dominatingSetCoTrapezoidGraphsDec, verify, hx]
    | some i =>
      simp only [dominatingSetCoTrapezoidGraphsDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨c, hl, ha⟩ := complete hx hw hf
        exact ⟨bitEncode c, by simpa using hl, (check hx (bitDecode_bitEncode c)).mpr ha⟩
      · rintro ⟨w, -, hv⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hv).1).2
        exact sound ((check hx hc).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
