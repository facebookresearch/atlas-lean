/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# SAT reduces to binary longest common subsequence

This module proves `satDec_polyManyOneRed_longestCommonSubsequence`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

section Helpers

open List (replicate)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Word := List Bool

private def slot (b : Bool) : Word := if b then [true, false] else [false]

private def gaps : ℕ → (ℕ → Bool) → Word
  | 0, _ => []
  | n + 1, f => slot (f 0) ++ gaps n (fun i => f (i + 1))

private theorem gaps_eq (n : ℕ) (f : ℕ → Bool) :
    gaps n f = (List.range n).flatMap (fun i => slot (f i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [gaps, ih, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map]

private theorem gaps_snoc (n : ℕ) (f : ℕ → Bool) :
    gaps (n + 1) f = gaps n f ++ slot (f n) := by
  simp [gaps_eq, List.range_succ, List.flatMap_append]

private theorem gaps_zeros (n : ℕ) (f : ℕ → Bool) : (gaps n f).count false = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [gaps, List.count_append, ih]
    cases f 0 <;> simp [slot, Nat.add_comm]

private theorem gaps_mono {n : ℕ} {f g : ℕ → Bool}
    (h : ∀ p < n, f p = true → g p = true) : (gaps n f).Sublist (gaps n g) := by
  induction n generalizing f g with
  | zero => exact .refl _
  | succ n ih =>
    rw [gaps, gaps]
    apply List.Sublist.append _ (ih fun p hp => h (p + 1) (by omega))
    cases hf : f 0 with
    | true => rw [h 0 (by omega) hf]
    | false =>
      cases g 0
      · exact .refl _
      · exact .cons _ (.refl _)

private def hasOne (w : Word) (p : ℕ) : Prop :=
  ∃ a b, w = a ++ true :: b ∧ a.count false = p

private theorem hasOne_gaps (n : ℕ) (f : ℕ → Bool) (p : ℕ) :
    hasOne (gaps n f) p ↔ p < n ∧ f p = true := by
  induction n generalizing f p with
  | zero => simp [hasOne, gaps]
  | succ n ih =>
    rw [gaps]
    have zeroStep (w : Word) : hasOne (false :: w) p ↔
        ∃ q, p = q + 1 ∧ hasOne w q := by
      constructor
      · rintro ⟨_ | ⟨a, l⟩, r, h, rfl⟩
        · simp at h
        · obtain ⟨rfl, rfl⟩ := List.cons.inj h
          exact ⟨_, by simp, l, r, rfl, rfl⟩
      · rintro ⟨q, rfl, l, r, rfl, rfl⟩
        exact ⟨false :: l, r, rfl, by simp⟩
    have oneStep (w : Word) : hasOne (true :: w) p ↔ p = 0 ∨ hasOne w p := by
      constructor
      · rintro ⟨_ | ⟨a, l⟩, r, h, rfl⟩
        · exact .inl rfl
        · obtain ⟨rfl, rfl⟩ := List.cons.inj h
          exact .inr ⟨l, r, rfl, by simp⟩
      · rintro (rfl | ⟨l, r, rfl, rfl⟩)
        · exact ⟨[], w, rfl, rfl⟩
        · exact ⟨true :: l, r, rfl, by simp⟩
    cases p with
    | zero => cases f 0 <;> simp [slot, zeroStep, oneStep]
    | succ p => cases f 0 <;> simp [slot, zeroStep, oneStep, ih]

private theorem splitMatchedOne {a b w : Word} (h : (a ++ true :: b).Sublist w) :
    ∃ l r, w = l ++ true :: r ∧ a.Sublist l ∧ b.Sublist r := by
  obtain ⟨l, t, rfl, ha, ht⟩ := List.append_sublist_iff.mp h
  obtain ⟨m, r, rfl, hm, hb⟩ := List.cons_sublist_iff.mp ht
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hm
  exact ⟨l ++ p, q ++ r, by simp, List.sublist_append_of_sublist_left ha,
    hb.trans (List.sublist_append_right _ _)⟩

private theorem twoMarked {w : Word} {p q : ℕ} (hp : hasOne w p) (hq : hasOne w q)
    (hpq : p < q) :
    ∃ l m r, w = l ++ true :: (m ++ true :: r) ∧
      l.count false = p ∧ l.count false + m.count false = q := by
  obtain ⟨a, b, hw, ha⟩ := hp
  obtain ⟨c, d, hw', hc⟩ := hq
  rcases List.append_eq_append_iff.mp (hw.symm.trans hw') with ⟨e, he, ht⟩ | ⟨e, he, _⟩
  · subst c
    cases e with
    | nil =>
      rw [List.append_nil] at hc
      omega
    | cons a' m =>
      obtain ⟨rfl, hb⟩ := List.cons.inj ht
      refine ⟨a, m, d, ?_, ha, by simpa using hc⟩
      simpa only [List.append_assoc, List.cons_append] using hw'
  · rw [he, List.count_append] at ha
    omega

private def evenSlots (f : ℕ → Bool) (p : ℕ) : Bool :=
  if p % 2 = 0 then f (p / 2) else false

private def spine (n : ℕ) (f : ℕ → Bool) : Word := gaps (2 * n) (evenSlots f)

private theorem spine_succ (n : ℕ) (f : ℕ → Bool) :
    spine (n + 1) f = (slot (f 0) ++ [false]) ++ spine n (fun i => f (i + 1)) := by
  unfold spine
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, gaps, gaps]
  have h (i : ℕ) : evenSlots f (i + 1 + 1) = evenSlots (fun i => f (i + 1)) i := by
    simp only [evenSlots, show (i + 1 + 1) % 2 = i % 2 by omega,
      show (i + 1 + 1) / 2 = i / 2 + 1 by omega]
  rw [funext h, List.append_assoc]
  rfl

private theorem spine_ones (n : ℕ) (f : ℕ → Bool) :
    (spine n f).count true = (List.ofFn (fun i : Fin n => f i)).count true := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [spine_succ, List.ofFn_succ, List.count_append, ih]
    cases hf : f 0 <;>
      simp [hf, slot, Nat.add_comm]

private theorem spine_extract (n : ℕ) (w : Word)
    (h : w.Sublist (spine n (fun _ => true))) (hz : w.count false = 2 * n) :
    ∃ f, w = spine n f := by
  induction n generalizing w with
  | zero => exact ⟨fun _ => false, by simpa [spine, gaps] using h⟩
  | succ n ih =>
    rw [spine_succ] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp h
    have ha' := ha.count_le false
    have hb' := hb.count_le false
    change a.Sublist [true, false, false] at ha
    change a.count false ≤ ([true, false, false] : Word).count false at ha'
    change b.count false ≤ (gaps (2 * n) _).count false at hb'
    rw [gaps_zeros] at hb'
    change a.count false ≤ 2 at ha'
    rw [List.count_append] at hz
    have hza : a.count false = 2 := by omega
    obtain ⟨f, rfl⟩ := ih b hb (by omega)
    have casesA : a = [true, false, false] ∨ a = [false, false] := by
      rw [List.sublist_cons_iff] at ha
      rcases ha with ha | ⟨r, rfl, hr⟩
      · right
        have hn := ha.length_le
        have hc : a.count false ≤ a.length := List.count_le_length
        exact ha.eq_of_length (by change a.length ≤ 2 at hn; change a.length = 2; omega)
      · left
        have hz' : r.count false = 2 := by simpa using hza
        have hl := hr.length_le
        have hc : r.count false ≤ r.length := List.count_le_length
        have he := hr.eq_of_length (by change r.length ≤ 2 at hl; change r.length = 2; omega)
        simp [he]
    rcases casesA with rfl | rfl
    · exact ⟨fun p => if p = 0 then true else f (p - 1), by simp [spine_succ, slot]⟩
    · exact ⟨fun p => if p = 0 then false else f (p - 1), by simp [spine_succ, slot]⟩

-- The extra zero permits a single shift. Both endpoints would require a shift at the
-- first selected gap and no shift at the second, which an embedding cannot do.
private def constraint (n i j : ℕ) : Word :=
  gaps (2 * n + 1) (fun p => decide (p ≠ 2 * i ∧ p ≠ 2 * j + 1))

private theorem constraint_fits {n i j : ℕ} {f : ℕ → Bool} (hi : f i = false) :
    (spine n f).Sublist (constraint n i j) := by
  unfold spine constraint
  rw [gaps_snoc]
  apply List.sublist_append_of_sublist_left
  apply gaps_mono
  intro p _ hp
  have hpi : p ≠ 2 * i := by
    rintro rfl
    simp [evenSlots, hi] at hp
  have hpj : p ≠ 2 * j + 1 := by
    rintro rfl
    simp [evenSlots] at hp
  simp [hpi, hpj]

private theorem constraint_fits_right {n i j : ℕ} {f : ℕ → Bool} (hj : f j = false) :
    (spine n f).Sublist (constraint n i j) := by
  unfold spine constraint
  rw [gaps]
  apply List.sublist_append_of_sublist_right
  apply gaps_mono
  intro p _ hp
  have hEven : p % 2 = 0 := by
    by_contra h
    simp [evenSlots, h] at hp
  have hpi : p + 1 ≠ 2 * i := by omega
  have hpj : p + 1 ≠ 2 * j + 1 := by
    intro h
    have : p = 2 * j := by omega
    subst p
    simp [evenSlots, hj] at hp
  exact decide_eq_true ⟨hpi, hpj⟩

private theorem constraint_excludes {n i j : ℕ} {f : ℕ → Bool}
    (hij : i < j) (hj : j < n) (h : (spine n f).Sublist (constraint n i j)) :
    ¬ (f i = true ∧ f j = true) := by
  rintro ⟨hi', hj'⟩
  have hi₀ : hasOne (spine n f) (2 * i) :=
    (hasOne_gaps _ _ _).mpr ⟨by omega, by simp [evenSlots, hi']⟩
  have hj₀ : hasOne (spine n f) (2 * j) :=
    (hasOne_gaps _ _ _).mpr ⟨by omega, by simp [evenSlots, hj']⟩
  obtain ⟨a, b, c, he, ha, hb⟩ := twoMarked hi₀ hj₀ (by omega)
  rw [he] at h
  obtain ⟨l, t, ht, hl, hrest⟩ := splitMatchedOne h
  obtain ⟨m, r, hr, hm, htail⟩ := splitMatchedOne hrest
  have hw : constraint n i j = l ++ true :: (m ++ true :: r) := by rw [ht, hr]
  have hzones := gaps_zeros (2 * n + 1) (fun p => decide (p ≠ 2 * i ∧ p ≠ 2 * j + 1))
  change (constraint n i j).count false = _ at hzones
  have hwzeros := gaps_zeros (2 * n) (evenSlots f)
  change (spine n f).count false = _ at hwzeros
  rw [hw] at hzones
  rw [he] at hwzeros
  simp only [List.count_append, List.count_cons_of_ne (by decide : true ≠ false)] at hzones hwzeros
  have hla := hl.count_le false
  have hmb := hm.count_le false
  have hrc := htail.count_le false
  have hli : l.count false ≠ 2 * i := by
    intro hli
    have hgap : hasOne (constraint n i j) (2 * i) := ⟨l, _, hw, hli⟩
    simp [constraint, hasOne_gaps] at hgap
  have hlj : l.count false + m.count false ≠ 2 * j + 1 := by
    intro hlj
    have hgap : hasOne (constraint n i j) (2 * j + 1) :=
      ⟨l ++ true :: m, r, by simp [hw], by simpa using hlj⟩
    simp [constraint, hasOne_gaps] at hgap
  omega

private def budget (z k : ℕ) : Word :=
  replicate z false ++ (replicate k (true :: replicate z false)).flatten

private theorem budget_ones (z k : ℕ) : (budget z k).count true = k := by
  have hz : (replicate z false).count true = 0 := by simp [List.count_replicate]
  have h (k : ℕ) : (replicate k (true :: replicate z false)).flatten.count true = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, List.count_cons_self, hz, ih]
      omega
  simp [budget, hz, h]

private theorem budget_fits {w : Word} {z k : ℕ}
    (hz : w.count false ≤ z) (hk : w.count true ≤ k) : w.Sublist (budget z k) := by
  suffices h : ∀ a ≤ z, w.count false ≤ a →
      w.Sublist (replicate a false ++ (replicate k (true :: replicate z false)).flatten) from
    h z le_rfl hz
  clear hz
  induction w generalizing k with
  | nil => exact fun _ _ _ => List.nil_sublist _
  | cons b w ih =>
    intro a ha hw
    cases b with
    | false =>
      cases a with
      | zero => simp at hw
      | succ a =>
        exact .cons_cons _ (ih (by simpa using hk) a (by omega) (by simpa using hw))
    | true =>
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append]
        apply List.sublist_append_of_sublist_right
        exact .cons_cons _ (ih (by simpa using hk) z le_rfl ((by simpa using hw : _ ≤ a).trans ha))

private theorem bool_length (w : Word) : w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> omega


open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits mem_edges edge_increasing
  cliqueToDensest)

private def lcsInstance (k n : ℕ) (es : List (ℕ × ℕ)) : LongestCommonSubsequenceInstance :=
  (spine n (fun _ => true) :: budget (2 * n) k :: es.map (fun e => constraint n e.1 e.2), 2 * n + k)

private theorem spine_count (n : ℕ) (f : ℕ → Bool) :
    (spine n f).count true = (Finset.univ.filter (fun i : Fin n => f i = true)).card := by
  rw [spine_ones, KGVerify.count_ofFn]

private theorem lcsInstance_iff (k n : ℕ) (f : ℕ × ℕ → Bool) :
    LongestCommonSubsequenceFeasible (lcsInstance k n (edgesOfBits n ((pairs n).map (not ∘ f)))) ↔
      ∃ s, (toGraph n ((pairs n).map f)).IsNClique k s := by
  let es := edgesOfBits n ((pairs n).map (not ∘ f))
  have forbidden {i j : ℕ} (hij : i < j) (hj : j < n) :
      (i, j) ∈ es ↔ f (i, j) = false := by
    rw [show es = edgesOfBits n ((pairs n).map (not ∘ f)) from rfl,
      mem_edges (by simp) hij hj, adjBits_map_pairs _ hij hj]
    simp [Function.comp_apply]
  constructor
  · rintro ⟨w, hw, hSub⟩
    have hbase : w.Sublist (spine n (fun _ => true)) := hSub _ (by simp [lcsInstance])
    have hbudget : w.Sublist (budget (2 * n) k) := hSub _ (by simp [lcsInstance])
    have hz := hbase.count_le false
    have ht := hbudget.count_le true
    change w.count false ≤ (gaps (2 * n) _).count false at hz
    rw [gaps_zeros] at hz
    rw [budget_ones] at ht
    change 2 * n + k ≤ w.length at hw
    rw [bool_length] at hw
    have hz' : w.count false = 2 * n := by omega
    have ht' : w.count true = k := by omega
    obtain ⟨g, rfl⟩ := spine_extract n w hbase hz'
    let s := Finset.univ.filter (fun i : Fin n => g i = true)
    have test (i j : Fin n) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
        (toGraph n ((pairs n).map f)).Adj i j := by
      have hi' : g i = true := (Finset.mem_filter.mp hi).2
      have hj' : g j = true := (Finset.mem_filter.mp hj).2
      refine ⟨ne_of_lt hij, ?_⟩
      rw [adjBits_map_pairs f hij j.isLt]
      cases h : f (i, j) with
      | true => rfl
      | false =>
        have hem := (forbidden hij j.isLt).mpr h
        have hs : (spine n g).Sublist (constraint n i j) :=
          hSub _ (by
            simp only [lcsInstance, List.mem_cons]
            exact Or.inr (Or.inr (List.mem_map.mpr ⟨(i, j), hem, rfl⟩)))
        exact (constraint_excludes hij j.isLt hs ⟨hi', hj'⟩).elim
    refine ⟨s, SimpleGraph.IsNClique.mk ?_ ((spine_count n g).symm.trans ht')⟩
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact test i j hi hj h
    · exact (test j i hj hi h).symm
  · rintro ⟨s, hs⟩
    let g (i : ℕ) : Bool := if hi : i < n then decide ((⟨i, hi⟩ : Fin n) ∈ s) else false
    have mem (i : Fin n) : g i = true ↔ i ∈ s := by simp [g, i.isLt]
    have card : (spine n g).count true = k := by
      rw [spine_count]
      simpa only [mem, Finset.filter_mem_eq_inter, Finset.univ_inter] using hs.card_eq
    have zeros : (spine n g).count false = 2 * n := gaps_zeros _ _
    refine ⟨spine n g, by simp [lcsInstance, bool_length, card, zeros], ?_⟩
    intro u hu
    simp only [lcsInstance, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨⟨i, j⟩, he, rfl⟩
    · exact gaps_mono (fun p _ hp => by
        by_cases he : p % 2 = 0 <;> simp_all [evenSlots])
    · exact budget_fits zeros.le card.le
    · obtain ⟨hij, hj⟩ := edge_increasing he
      by_cases hi : g i = false
      · exact constraint_fits hi
      · have hj' : g j = false := by
          by_contra hj'
          have hi₁ := (mem ⟨i, hij.trans hj⟩).mp (by simpa using hi)
          have hj₁ := (mem ⟨j, hj⟩).mp (by simpa using hj')
          have hadj := hs.isClique hi₁ hj₁ (ne_of_lt (show (⟨i, hij.trans hj⟩ : Fin n) < ⟨j, hj⟩
            from hij))
          have hbit : adjBits n ((pairs n).map f) i j = true := hadj.2
          rw [adjBits_map_pairs _ hij hj, (forbidden hij hj).mp he] at hbit
          cases hbit
        exact constraint_fits_right hj'


open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Computability (encodeNat decodeNat decode_encodeNat)

private theorem polyLengthCode : IsPolyTime (fun x : Word => encodeNat x.length) := by
  have h (x : Word) : firstFrame (delimit (encodeNat x.length)) = encodeNat x.length := by
    simpa only [List.append_nil] using firstFrame_delimit (encodeNat x.length) []
  simpa only [Function.comp_def, h] using polyFramedLength.comp polyFirstFrame

private def unaryField (keepHead : Bool) : Word → Word :=
  scan (fun (before : Bool) b =>
    (before && b, if before then if keepHead && b then [true] else []
      else if keepHead then [] else [b])) (fun _ => []) true

private theorem unaryField_encode (keepHead : Bool) (n : ℕ) (r : Word) :
    unaryField keepHead (replicate n true ++ false :: r) =
      if keepHead then replicate n true else r := by
  have tail : scan (fun (before : Bool) b =>
    (before && b, if before then if keepHead && b then [true] else []
      else if keepHead then [] else [b])) (fun _ => []) false r = if keepHead then [] else r := by
    cases keepHead <;> induction r <;> simp_all [scan]
  induction n with
  | zero => simpa [unaryField, scan] using tail
  | succ n ih => cases keepHead <;> simp_all [unaryField, scan, List.replicate_succ]

private def vertexField (x : Word) := unaryField true (unaryField false x)

private theorem polyVertices : IsPolyTime vertexField :=
  (polyScan _ _ _ : IsPolyTime (unaryField false)).comp
    (polyScan _ _ _ : IsPolyTime (unaryField true))

private theorem gaps_pairs (n : ℕ) (f : ℕ → Bool) :
    gaps (2 * n) f =
      (List.range n).flatMap (fun p => slot (f (2 * p)) ++ slot (f (2 * p + 1))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, gaps, gaps, ih, List.range_succ_eq_map]
    have he : (fun p : ℕ => slot (f (2 * p + 1 + 1)) ++ slot (f (2 * p + 1 + 1 + 1))) =
        (fun p : ℕ => slot (f (2 * p.succ)) ++ slot (f (2 * p.succ + 1))) := by
      funext p
      rw [show 2 * p.succ = 2 * p + 1 + 1 by omega]
    simp only [List.flatMap_cons, List.flatMap_map, Nat.mul_zero, Nat.zero_add,
      List.append_assoc, he]

private theorem constraint_blocks (n i j : ℕ) (hi : i < n) :
    constraint n i j = ((List.range n).flatMap fun p =>
      slot (decide (p ≠ i)) ++ slot (decide (p ≠ j))) ++ [true, false] := by
  rw [constraint, gaps_snoc, gaps_pairs]
  have he (p : ℕ) : (2 * p ≠ 2 * i ∧ 2 * p ≠ 2 * j + 1) ↔ p ≠ i := by omega
  have ho (p : ℕ) : (2 * p + 1 ≠ 2 * i ∧ 2 * p + 1 ≠ 2 * j + 1) ↔ p ≠ j := by omega
  have hn : decide (n ≠ i) = true := decide_eq_true (by omega)
  simp only [he, ho, hn, slot, ↓reduceIte]

private def encodedConstraint (v e : Word) : Word :=
  ((List.range v.length).flatMap fun p =>
    slot (decide (p ≠ decodeNat (firstFrame e))) ++ slot (decide (p ≠ decodeNat (afterFrame e)))) ++
      [true, false]

private theorem polyEncodedConstraint : IsPolyTime (fun s => encodedConstraint (firstFrame s)
    (afterFrame s)) := by
  have hp := polyFirstFrame.comp polyLengthCode
  have he := polyAfterFrame
  have hslot {a : Word → Word} (ha : IsPolyTime a) :
      IsPolyTime fun s => slot (decide ((firstFrame s).length ≠ decodeNat (a s))) := by
    unfold slot
    apply polyIte _ (polyConst [true, false]) (polyConst [false])
    simpa [Function.comp_def, decode_encodeNat, decide_not] using polyNotB (polyNatEq hp ha)
  let emit (i e : Word) := slot (decide (i.length ≠ decodeNat (firstFrame e))) ++
    slot (decide (i.length ≠ decodeNat (afterFrame e)))
  have ht := polyTabulate (f := emit) polyFirstFrame polyAfterFrame
    (polyAppend (hslot (he.comp polyFirstFrame)) (hslot (he.comp polyAfterFrame)))
  simpa only [emit, List.length_replicate, encodedConstraint]
    using polyAppend ht (polyConst [true, false])

private def encodedEdges (v es : Word) : Word :=
  (List.range (FrameMap.frameMarks es).length).flatMap fun p =>
    delimit (bitEncode (encodedConstraint v (frameAt (encodeNat p) es)))

private theorem polyEncodedEdges {v es : Word → Word} (hv : IsPolyTime v) (he : IsPolyTime es) :
    IsPolyTime (fun s => encodedEdges (v s) (es s)) := by
  have hn := he.comp (polyScan FrameMap.marksStep (fun _ => []) false)
  have hctx := polyPack hv he
  have hs := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hf := polyFrameAt (polyFirstFrame.comp polyLengthCode) ht
  let emit (i c : Word) := delimit (bitEncode
    (encodedConstraint (firstFrame c) (frameAt (encodeNat i.length) (afterFrame c))))
  have hb : IsPolyTime (fun s => emit (firstFrame s) (afterFrame s)) := by
    simpa only [emit, Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (((polyPack hs hf).comp polyEncodedConstraint).comp
        ((polyEncode (α := Word)).comp polyDelimit))
  have h := polyTabulate (f := emit) hn hctx hb
  simpa only [encodedEdges, emit, Function.comp_def, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, FrameMap.frameMarks] using h

private theorem enumFrames (v : Word) (ps : List Word) :
    (List.range ps.length).flatMap
      (fun p => delimit (bitEncode (encodedConstraint v (ps.getD p [])))) =
      (ps.map (fun e => delimit (bitEncode (encodedConstraint v e)))).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, List.getD_cons_zero,
      List.getD_cons_succ, List.map_cons, List.flatten_cons, ih]

private theorem encodedEdges_eq (v : Word) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < v.length ∧ e.2 < v.length) :
    encodedEdges v (bitEncode es) =
      bitEncode (es.map (fun e => constraint v.length e.1 e.2)) := by
  change encodedEdges v ((es.map bitEncode).map delimit).flatten = _
  unfold encodedEdges
  rw [FrameMap.frameMarks_frames, List.length_replicate]
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [enumFrames]
  change ((es.map bitEncode).map _).flatten =
    (((es.map (fun e => constraint v.length e.1 e.2)).map bitEncode).map delimit).flatten
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨i, j⟩ := e
  obtain ⟨hi, hj⟩ := h _ he
  have hc : encodedConstraint v (bitEncode (i, j)) = constraint v.length i j := by
    rw [constraint_blocks _ _ _ hi]
    change encodedConstraint v (delimit (encodeNat i) ++ encodeNat j) = _
    simp [encodedConstraint, decode_encodeNat]
  simp [Function.comp_def, hc]

private def rawEdges (x : Word) := firstFrame (afterFrame (cliqueToDensest (flipKG x)))

private theorem polyRawEdges : IsPolyTime rawEdges :=
  (isPolyTime_flipKG.comp isPolyTime_cliqueToDensest).comp (polyAfterFrame.comp polyFirstFrame)

private theorem rawEdges_encode (k n : ℕ) (f : ℕ × ℕ → Bool) :
    rawEdges (encodeKG k n ((pairs n).map f)) =
      bitEncode (edgesOfBits n ((pairs n).map (not ∘ f))) := by
  unfold rawEdges flipKG
  simp only [decodeKG_encodeKG, List.map_map]
  unfold cliqueToDensest
  simp only [decodeKG_encodeKG, List.length_map, ite_true]
  change firstFrame (afterFrame (delimit (bitEncode n) ++
    (delimit (bitEncode (edgesOfBits n ((pairs n).map (not ∘ f)))) ++ _))) = _
  simp

private def wholeSpine (v : Word) : Word := v.flatMap (fun _ => [true, false, false])

private theorem wholeSpine_eq (v : Word) :
    wholeSpine v = spine v.length (fun _ => true) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons, spine_succ, ← ih]
    rfl

private theorem polyExpandConst (w : Word) :
    IsPolyTime (fun x : Word => x.flatMap (fun _ => w)) := by
  let step (_ : Unit) (_ : Bool) : Unit × Word := ((), w)
  have h (x : Word) : scan step (fun _ => []) () x = x.flatMap (fun _ => w) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      change w ++ scan step (fun _ => []) () x = w ++ x.flatMap (fun _ => w)
      exact congrArg (w ++ ·) ih
  rw [← funext h]
  exact polyScan step (fun _ => []) ()

private theorem repeat_tabulate (w : Word) (k : ℕ) :
    (List.range k).flatMap (fun _ => w) = (replicate k w).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.replicate_succ,
      List.flatten_cons, ih]

private theorem polyBudget {v k : Word → Word} (hv : IsPolyTime v) (hk : IsPolyTime k) :
    IsPolyTime (fun x => budget (2 * (v x).length) (k x).length) := by
  have hz : IsPolyTime (fun x => replicate (2 * (v x).length) false) := by
    have he (w : Word) :
        w.flatMap (fun _ => [false, false]) = replicate (2 * w.length) false := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        rw [List.flatMap_cons, ih, List.length_cons,
          show 2 * (w.length + 1) = 2 + 2 * w.length by omega, List.replicate_add]
        rfl
    simpa only [Function.comp_def, he] using hv.comp (polyExpandConst [false, false])
  have h := polyTabulate hk hz (f := fun _ z => true :: z)
    (by simpa only [List.singleton_append] using polyAppend (polyConst [true]) polyAfterFrame)
  simpa only [repeat_tabulate, budget] using polyAppend hz h

private def graphToLcs (x : Word) : Word :=
  let k := unaryField true x
  let v := vertexField x
  delimit (delimit (bitEncode (wholeSpine v)) ++
    (delimit (bitEncode (budget (2 * v.length) k.length)) ++ encodedEdges v (rawEdges x))) ++
      encodeNat (2 * v.length + k.length)

private theorem polyGraphToLcs : IsPolyTime graphToLcs := by
  have hk : IsPolyTime (unaryField true) := polyScan _ _ _
  have hv := polyVertices
  have hbound : IsPolyTime fun x => encodeNat (2 * (vertexField x).length +
      (unaryField true x).length) := by
    simpa only [Function.comp_def, List.length_append, ← two_mul] using
      (polyAppend (polyAppend hv hv) hk).comp polyLengthCode
  have hframe : IsPolyTime (fun w : Word => delimit (bitEncode w)) := polyEncode.comp polyDelimit
  have hspine : IsPolyTime (fun x => delimit (bitEncode (wholeSpine (vertexField x)))) :=
    (hv.comp (polyExpandConst [true, false, false])).comp hframe
  have hbudget : IsPolyTime (fun x => delimit
      (bitEncode (budget (2 * (vertexField x).length) (unaryField true x).length))) :=
    (polyBudget hv hk).comp hframe
  exact polyPack (polyAppend hspine (polyAppend hbudget (polyEncodedEdges hv polyRawEdges))) hbound

private theorem graphToLcs_encode (k n : ℕ) (f : ℕ × ℕ → Bool) :
    graphToLcs (encodeKG k n ((pairs n).map f)) =
      bitEncode (lcsInstance k n (edgesOfBits n ((pairs n).map (not ∘ f)))) := by
  let es := edgesOfBits n ((pairs n).map (not ∘ f))
  have hv : vertexField (encodeKG k n ((pairs n).map f)) = replicate n true := by
    simp [encodeKG, vertexField, unaryField_encode]
  have hk : unaryField true (encodeKG k n ((pairs n).map f)) = replicate k true := by
    simp [encodeKG, unaryField_encode]
  have he : ∀ e ∈ es, e.1 < (replicate n true).length ∧ e.2 < (replicate n true).length := by
    intro e he
    obtain ⟨hij, hj⟩ := edge_increasing he
    simpa only [List.length_replicate] using And.intro (hij.trans hj) hj
  simp only [graphToLcs, hv, hk, rawEdges_encode, wholeSpine_eq]
  rw [encodedEdges_eq _ _ he]
  simp only [List.length_replicate]
  rfl

private theorem graphToLcs_correct (k n : ℕ) (f : ℕ × ℕ → Bool) :
    cliqueDec (encodeKG k n ((pairs n).map f)) =
      longestCommonSubsequenceDec (graphToLcs (encodeKG k n ((pairs n).map f))) := by
  rw [graphToLcs_encode, Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true,
    longestCommonSubsequenceDec, bitDecode_bitEncode]
  simp [lcsInstance_iff]

private theorem clique_output_form (x : Word) :
    ∃ k n f, reduceClique x = encodeKG k n ((pairs n).map f) := by
  unfold reduceClique
  split
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨1, 0, fun _ => false, rfl⟩

end Helpers

/-- **SAT reduces to LONGEST COMMON SUBSEQUENCE of a list of binary strings.** The number of
strings is part of the input. The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LONGEST COMMON SUBSEQUENCE; D. Maier, "The complexity of some problems on
subsequences and supersequences" (1978). -/
public theorem satDec_polyManyOneRed_longestCommonSubsequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestCommonSubsequenceDec
    := by
  refine ⟨graphToLcs ∘ Cslib.Complexity.Karp.reduceClique,
    Cslib.Complexity.Karp.isPolyTime_reduceClique.comp polyGraphToLcs, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique]
  obtain ⟨k, n, f, h⟩ := clique_output_form x
  simpa only [Function.comp_apply, h] using graphToLcs_correct k n f

end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
