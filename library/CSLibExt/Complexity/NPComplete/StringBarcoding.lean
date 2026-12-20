/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STRING BARCODING is NP-complete

Source:
G. Lancia and R. Rizzi, "The approximability of the String Barcoding problem", Algorithms for
Molecular Biology 1 (2006), article 12, doi:10.1186/1748-7188-1-12 (problem introduced by
S. Rash and D. Gusfield, "String barcoding: uncovering optimal virus signatures", RECOMB 2002,
doi:10.1145/565196.565229).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

/-!
# SAT reduces to STRING BARCODING

The construction here starts from the three-coloring reduction. A vertex has three letters,
one for each color. The three pairs at each vertex require two letters to be chosen; the
pairs along edges forbid adjacent vertices from omitting the same color. Each pair is given
a fresh tag, which occurs alone and with its two letters. The empty string forces the tag
probes, leaving a budget of two probes per vertex.
-/

/-- An instance: the alphabet size `|Σ|`, the strings `v₁, ..., vₙ`, and the bound `K`. -/
abbrev StringBarcodingInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: the strings are over `Σ` and pairwise distinct (`V` is a
set). -/
def WellFormed (i : StringBarcodingInstance) : Prop :=
  (∀ v ∈ i.2.1, ∀ a ∈ v, a < i.1) ∧ i.2.1.Nodup

/-- A testing set of at most `K` strings over `Σ` exists: a set `Π` such that any two
distinct strings of `V` are separated by some `π ∈ Π` occurring as a substring in exactly one
of them. -/
def StringBarcodingFeasible (i : StringBarcodingInstance) : Prop :=
  ∃ P : Finset (List ℕ), P.card ≤ i.2.2 ∧ (∀ π ∈ P, ∀ a ∈ π, a < i.1) ∧
    ∀ v ∈ i.2.1, ∀ w ∈ i.2.1, v ≠ w → ∃ π ∈ P, ¬ (π <:+: v ↔ π <:+: w)

open Classical in
/-- STRING BARCODING as a decision problem over bitstrings. -/
noncomputable def stringBarcodingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := StringBarcodingInstance) x with
  | some i => decide (WellFormed i ∧ StringBarcodingFeasible i)
  | none => false

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polySize polyLengthLe polyDecode polyEncode)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private abbrev Bits := List Bool
private abbrev Pairs := List (ℕ × ℕ)

/-! ### A polynomial-time pass over a shrinking input

One step may emit more than a constant number of bits. We reserve space for all chunks in
advance, releasing one padding bit for each output bit. This bounds the growth even on
malformed loop states, as required by `IsPolyTime.iterate`.
-/

private def trimStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyTrim {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have hs : IsPolyTime trimStep := polyIte (polyFirstFrame.comp polyIsEmpty)
    (polyDecode (f := id) polyEncode)
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have ht := hs.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold trimStep
    split
    · omega
    · have := length_frames s
      simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  have run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
      afterFrame (trimStep^[k] (delimit a ++ b)) = b.drop a.length := by
    induction a generalizing k b with
    | nil =>
      rw [Function.iterate_fixed (show trimStep (delimit [] ++ b) = _ from
        ite_eq_left (by rw [firstFrame_delimit]; rfl))]
      simp
    | cons c a ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, show trimStep (delimit (c :: a) ++ b) =
          delimit a ++ b.tail by simp [trimStep], ih _ k (by simpa using hk)]
        simp
  convert ((polyPack hf hg).comp ht).comp polyAfterFrame using 1
  funext x
  exact (run (f x) (g x) _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def passStep (next emit : Bits → Bits) (s : Bits) : Bits :=
  let pad := firstFrame s
  let x := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if x.isEmpty then s
  else if decide ((emit x).length ≤ pad.length) then
    delimit (pad.drop (emit x).length) ++ (delimit (next x) ++ (acc ++ emit x))
  else s

private theorem passPoly {next emit : Bits → Bits} (hn : IsPolyTime next)
    (he : IsPolyTime emit) (hl : ∀ s, (next s).length ≤ s.length) :
    IsPolyTime (fun s : Bits => (passStep next emit)^[(bitEncode s).length + 1] s) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hy := hx.comp he
  have hs : IsPolyTime (passStep next emit) :=
    polyIte (hx.comp polyIsEmpty) (polyDecode (f := id) polyEncode)
      (polyIte ((polyPair polyFirstFrame hy).comp polyLengthLe)
        (polyPack (polyTrim hy polyFirstFrame) (polyPack (hx.comp hn)
          (polyAppend (polyAfterFrame.comp polyAfterFrame) hy))) (polyDecode (f := id) polyEncode))
  apply hs.iterate 6
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [passStep, decide_eq_true_eq]
  split
  · omega
  split
  · have := hl (firstFrame (afterFrame s))
    have := length_frames s
    have := length_frames (afterFrame s)
    simp only [List.length_append, length_delimit, List.length_drop]
    omega
  · omega

-- On the named inputs `src a`, emit a chunk and move to a strictly shorter input.
-- No correctness assumption is needed off this family.
private theorem polyPass {α : Type} (src dst : α → Bits) (next emit : Bits → Bits)
    (hn : IsPolyTime next) (he : IsPolyTime emit) (hl : ∀ s, (next s).length ≤ s.length)
    (spec : ∀ a, (src a = [] ∧ dst a = []) ∨
      ∃ b, next (src a) = src b ∧ (src b).length < (src a).length ∧
        dst a = emit (src a) ++ dst b) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ a, f (src a) = dst a := by
  obtain ⟨p, hp⟩ := he.length_bound
  let q := Polynomial.X * p
  let init (s : Bits) := delimit (List.replicate (q.eval s.length) false) ++ (delimit s ++ [])
  have hi : IsPolyTime init :=
    polyPack (polySize q) (polyPack (polyDecode (f := id) polyEncode) (polyConst []))
  let finish := afterFrame ∘ afterFrame
  refine ⟨_, (hi.comp (passPoly hn he hl)).comp (polyAfterFrame.comp polyAfterFrame), ?_⟩
  have run (k : ℕ) (a : α) (pad acc : Bits) (hk : (src a).length ≤ k)
      (hpad : q.eval (src a).length ≤ pad.length) :
      finish ((passStep next emit)^[k] (delimit pad ++ (delimit (src a) ++ acc))) =
        acc ++ dst a := by
    induction k using Nat.strong_induction_on generalizing a pad acc with
    | ind k ih =>
      rcases spec a with ⟨hz, hd⟩ | ⟨b, hb, hlt, hd⟩
      · have fix : passStep next emit (delimit pad ++ (delimit (src a) ++ acc)) =
            delimit pad ++ (delimit (src a) ++ acc) := by simp only [passStep, firstFrame_delimit,
              afterFrame_delimit, hz, List.isEmpty_nil, ite_true]
        rw [Function.iterate_fixed fix]
        simp only [finish, Function.comp_apply, afterFrame_delimit, hd, List.append_nil]
      · obtain _ | k := k
        · omega
        have hne : (src a).isEmpty = false := by
          simp only [List.isEmpty_eq_false_iff]
          intro h
          simp [h] at hlt
        have bound : (emit (src a)).length + q.eval (src b).length ≤ pad.length := by
          apply le_trans _ hpad
          simp only [q, Polynomial.eval_mul, Polynomial.eval_X]
          have h := Nat.mul_le_mul_right (p.eval (src a).length) hlt
          have := Nat.mul_le_mul_left (src b).length (TM2Composition.eval_mono p hlt.le)
          rw [Nat.succ_mul] at h
          have := hp (src a)
          omega
        rw [Function.iterate_succ_apply]
        simp only [passStep, firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true,
          ite_false, decide_eq_true_eq,
          ite_eq_left (show (emit (src a)).length ≤ pad.length by omega), hb]
        rw [ih k (by omega) b _ _ (by omega) (by rw [List.length_drop]; omega), hd,
          List.append_assoc]
  intro a
  exact (run ((bitEncode (init (src a))).length + 1) a
    (List.replicate (q.eval (src a).length) false) [] (by
      simp only [init, length_bitEncode_bits, List.length_append, length_delimit]; omega)
    (by simp)).trans (List.nil_append _)

/-! ### Encoding a family of two-element demands by probes -/

private def tag (i : ℕ) := 2 * i + 1

private def words : Pairs → List (List ℕ)
  | [] => [[]]
  | (a, b) :: ds => [tag ds.length] :: [a, b, tag ds.length] :: words ds

private def target (n : ℕ) (ds : Pairs) : StringBarcodingInstance :=
  (6 * n + 2 * ds.length, words ds, ds.length + 2 * n)

private def Valid (n : ℕ) (ds : Pairs) : Prop :=
  ∀ p ∈ ds, p.1 < 6 * n ∧ p.2 < 6 * n ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0

private def Hits (ds : Pairs) (S : Finset ℕ) : Prop :=
  ∀ p ∈ ds, p.1 ∈ S ∨ p.2 ∈ S

private theorem wordLetters {n : ℕ} {ds : Pairs} (h : Valid n ds)
    {v : List ℕ} (hv : v ∈ words ds) {a : ℕ} (ha : a ∈ v) :
    (a < 6 * n ∧ a % 2 = 0) ∨ ∃ i < ds.length, a = tag i := by
  induction ds with
  | nil => simp [words] at hv; simp [hv] at ha
  | cons p ds ih =>
    obtain ⟨u, w⟩ := p
    obtain ⟨hu, hw, eu, ew⟩ := h (u, w) (by simp)
    simp only [words, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact .inr ⟨_, Nat.lt_succ_self _, List.mem_singleton.mp ha⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact .inl ⟨hu, eu⟩
      · exact .inl ⟨hw, ew⟩
      · exact .inr ⟨_, Nat.lt_succ_self _, rfl⟩
    · rcases ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hv with h' | ⟨i, hi, hi'⟩
      · exact .inl h'
      · exact .inr ⟨i, Nat.lt_succ_of_lt hi, hi'⟩

private theorem fresh {n : ℕ} {ds : Pairs} (h : Valid n ds) {v : List ℕ}
    (hv : v ∈ words ds) : tag ds.length ∉ v := by
  intro hm
  rcases wordLetters h hv hm with ⟨_, he⟩ | ⟨i, hi, he⟩ <;> unfold tag at he <;> omega

private theorem wellFormed {n : ℕ} {ds : Pairs} (h : Valid n ds) : WellFormed (target n ds) := by
  constructor
  · intro v hv a ha
    change a < 6 * n + 2 * ds.length
    rcases wordLetters h hv ha with ⟨hl, _⟩ | ⟨i, hi, rfl⟩
    · omega
    · unfold tag; omega
  · change (words ds).Nodup
    induction ds with
    | nil => simp [words]
    | cons p ds ih =>
      obtain ⟨a, b⟩ := p
      have ht : Valid n ds := fun p hp => h p (List.mem_cons_of_mem _ hp)
      simp only [words, List.nodup_cons]
      refine ⟨?_, fun hm => fresh ht hm (by simp), ih ht⟩
      simp only [List.mem_cons]
      exact fun hm => hm.elim (by simp) (fun hv => fresh ht hv (by simp))

private theorem separate {n : ℕ} {ds : Pairs} {S : Finset ℕ} (h : Valid n ds)
    (hs : Hits ds S) (ht : ∀ i < ds.length, tag i ∈ S) {v w : List ℕ}
    (hv : v ∈ words ds) (hw : w ∈ words ds) (he : ∀ a ∈ S, a ∈ v ↔ a ∈ w) : v = w := by
  induction ds with
  | nil => simp [words] at hv hw; exact hv.trans hw.symm
  | cons p ds ih =>
    obtain ⟨a, b⟩ := p
    have h' : Valid n ds := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have eq := he (tag ds.length) (ht _ (Nat.lt_succ_self _))
    have diff : ¬ (∀ x ∈ S, x ∈ [tag ds.length] ↔ x ∈ [a, b, tag ds.length]) := by
      intro same
      obtain ⟨_, _, ha, hb⟩ := h (a, b) (by simp)
      change a % 2 = 0 at ha
      change b % 2 = 0 at hb
      rcases hs (a, b) (by simp) with hm | hm
      · have : a = tag ds.length := List.mem_singleton.mp ((same a hm).mpr (by simp))
        unfold tag at this; omega
      · have : b = tag ds.length := List.mem_singleton.mp ((same b hm).mpr (by simp))
        unfold tag at this; omega
    simp only [words, List.mem_cons] at hv hw
    rcases hv with rfl | rfl | hv <;> rcases hw with rfl | rfl | hw
    · rfl
    · exact (diff he).elim
    · exact (fresh h' hw (eq.mp (by simp))).elim
    · exact (diff (fun x hx => (he x hx).symm)).elim
    · rfl
    · exact (fresh h' hw (eq.mp (by simp))).elim
    · exact (fresh h' hv (eq.mpr (by simp))).elim
    · exact (fresh h' hv (eq.mpr (by simp))).elim
    · exact ih h' (fun p hp => hs p (List.mem_cons_of_mem _ hp))
        (fun i hi => ht i (Nat.lt_succ_of_lt hi)) hv hw

private def tags (d : ℕ) := (Finset.range d).image (fun i => [tag i])

private theorem fromHits {n : ℕ} {ds : Pairs} (h : Valid n ds) {S : Finset ℕ}
    (hc : S.card ≤ 2 * n) (hs : Hits ds S) : StringBarcodingFeasible (target n ds) := by
  let T := (Finset.range ds.length).image tag ∪ S.filter (· < 6 * n)
  have ht (i) (hi : i < ds.length) : tag i ∈ T :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hh : Hits ds T := by
    intro p hp
    exact (hs p hp).imp (fun ha => Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨ha, (h p hp).1⟩)) (fun hb => Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hb, (h p hp).2.1⟩))
  refine ⟨T.image (fun a => [a]), Finset.card_image_le.trans ?_, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_range _).le) ((Finset.card_filter_le _ _).trans hc))
  · intro π hp a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain rfl := List.mem_singleton.mp ha
    change a < 6 * n + 2 * ds.length
    rcases Finset.mem_union.mp hx with h₁ | h₂
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
      have := Finset.mem_range.mp hi
      unfold tag; omega
    · have := (Finset.mem_filter.mp h₂).2
      omega
  · intro v hv w hw hne
    by_contra! hno
    apply hne (separate h hh ht hv hw ?_)
    intro a ha
    simpa only [List.singleton_infix_iff] using hno [a] (Finset.mem_image_of_mem _ ha)

private theorem tagWords (ds : Pairs) : [] ∈ words ds ∧
    (∀ i < ds.length, [tag i] ∈ words ds) ∧
    ∀ p ∈ ds, ∃ i < ds.length, [p.1, p.2, tag i] ∈ words ds := by
  induction ds with
  | nil => simp [words]
  | cons p ds ih =>
    obtain ⟨a, b⟩ := p
    refine ⟨by simp [words, ih.1], ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · simp [words]
      · simp [words, ih.2.1 i hl]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨ds.length, Nat.lt_succ_self _, by simp [words]⟩
      · obtain ⟨i, hi, hm⟩ := ih.2.2 p hp
        exact ⟨i, Nat.lt_succ_of_lt hi, by simp [words, hm]⟩

-- Separating the empty word from each singleton costs one probe per tag. Any probe
-- distinguishing a triple from its tag must start with one of its two even letters,
-- so replacing each remaining probe by its head yields a hitting set.
private theorem toHits {n : ℕ} {ds : Pairs} (h : Valid n ds)
    (hf : StringBarcodingFeasible (target n ds)) : ∃ S : Finset ℕ, S.card ≤ 2 * n ∧ Hits ds S := by
  obtain ⟨P, hc, _, sep⟩ := hf
  obtain ⟨h0, ht, hw⟩ := tagWords ds
  have sub : tags ds.length ⊆ P := by
    intro π hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hne⟩ := sep _ (ht _ (Finset.mem_range.mp hi)) _ h0 (by simp)
    simp only [List.infix_singleton_iff, List.infix_nil] at hne
    have he : q = [tag i] := by tauto
    exact he ▸ hq
  refine ⟨(P \ tags ds.length).image (fun q => q.headD 0), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset sub, tags, Finset.card_image_of_injective _
      (by intro i j hij; simp [tag] at hij; omega), Finset.card_range]
    change P.card ≤ ds.length + 2 * n at hc
    omega
  intro p hp
  obtain ⟨a, b⟩ := p
  obtain ⟨i, hi, hm⟩ := hw _ hp
  obtain ⟨q, hq, hne⟩ := sep _ hm _ (ht i hi) (by simp)
  have hin : q <:+: [a, b, tag i] := by
    by_contra hn
    exact hne ⟨fun hq => (hn hq).elim, fun hq => hq.trans (by simp [List.singleton_infix_iff])⟩
  have hout : ¬ q <:+: [tag i] := fun hs => hne (iff_of_true hin hs)
  have hd : q.headD 0 = a ∨ q.headD 0 = b := by
    have hsub := hin.sublist
    cases hsub with
    | cons_cons => exact .inl rfl
    | cons _ hb =>
      cases hb with
      | cons_cons => exact .inr rfl
      | cons _ ht' =>
        apply False.elim
        apply hout
        cases ht' with
        | cons _ hz => simp [List.sublist_nil.mp hz]
        | cons_cons _ hz => simp [List.sublist_nil.mp hz]
  have hn : q ∉ tags ds.length := by
    intro hq'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨_, _, ha, hb⟩ := h (a, b) hp
    change a % 2 = 0 at ha
    change b % 2 = 0 at hb
    change tag j = a ∨ tag j = b at hd
    unfold tag at hd; omega
  have mem := Finset.mem_image_of_mem (fun q : List ℕ => q.headD 0) (Finset.mem_sdiff.mpr ⟨hq, hn⟩)
  rcases hd with he | he
  · exact .inl (he ▸ mem : a ∈ _)
  · exact .inr (he ▸ mem : b ∈ _)

/-! ### Hitting the demands is equivalent to proper three-coloring -/

private def letter (u : ℕ) (c : Fin 3) : ℕ := 6 * u + 2 * c.val

private def triangle (u : ℕ) : Pairs :=
  [(letter u 0, letter u 1), (letter u 1, letter u 2), (letter u 2, letter u 0)]

private def cross (u v : ℕ) : Pairs :=
  [(letter u 0, letter v 0), (letter u 1, letter v 1), (letter u 2, letter v 2)]

private def triangles : ℕ → Pairs
  | 0 => []
  | n + 1 => triangle n ++ triangles n

private def demands (n : ℕ) (es : Pairs) := triangles n ++ es.flatMap fun p => cross p.1 p.2

private theorem memTriangles {p : ℕ × ℕ} {n : ℕ} :
    p ∈ triangles n ↔ ∃ u < n, p ∈ triangle u := by
  induction n with
  | zero => simp [triangles]
  | succ n ih =>
    rw [triangles, List.mem_append, ih]
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · exact ⟨u, Nat.lt_succ_of_lt hu, h⟩
    · rintro ⟨u, hu, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hl
      · exact .inl h
      · exact .inr ⟨u, hl, h⟩

private theorem validDemands {n : ℕ} {es : Pairs} (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    Valid n (demands n es) := by
  intro p hp
  simp only [demands, List.mem_append, memTriangles, List.mem_flatMap] at hp
  rcases hp with ⟨u, hu, h⟩ | ⟨e, he, h⟩
  · simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [letter] <;> omega
  · obtain ⟨hu, hv⟩ := hb e he
    simp only [cross, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [letter] <;> omega

private def choices (c : ℕ → Fin 3) (u : ℕ) :=
  (Finset.univ.erase (c u)).image (letter u)

private def picks (n : ℕ) (c : ℕ → Fin 3) := (Finset.range n).biUnion (choices c)

private theorem letterInj {i j : ℕ} {a b : Fin 3} (he : letter i a = letter j b) :
    i = j ∧ a = b := by
  unfold letter at he
  constructor
  · omega
  · apply Fin.ext; omega

private theorem memPicks {n u : ℕ} {c : ℕ → Fin 3} {k : Fin 3} :
    letter u k ∈ picks n c ↔ u < n ∧ k ≠ c u := by
  simp only [picks, choices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨v, hv, j, hj, he⟩
    obtain ⟨rfl, rfl⟩ := letterInj he
    exact ⟨hv, hj⟩
  · exact fun ⟨hu, hk⟩ => ⟨u, hu, k, hk, rfl⟩

private theorem cardPicks (n : ℕ) (c : ℕ → Fin 3) : (picks n c).card = 2 * n := by
  have h (u) : (choices c u).card = 2 := by
    rw [choices, Finset.card_image_of_injective _ (fun _ _ he => (letterInj he).2),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  rw [picks, Finset.card_biUnion]
  · simp [h, Nat.mul_comm]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp hy
    exact hij (letterInj he).1.symm

private theorem fromColor {n : ℕ} {es : Pairs} (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n)
    {c : ℕ → Fin 3} (hc : ColProper c es) : Hits (demands n es) (picks n c) := by
  intro p hp
  simp only [demands, List.mem_append, memTriangles, List.mem_flatMap] at hp
  rcases hp with ⟨u, hu, h⟩ | ⟨e, he, h⟩
  · simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [memPicks, hu, true_and] <;> omega
  · obtain ⟨hu, hv⟩ := hb e he
    have hne := hc e he
    simp only [cross, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [memPicks, hu, hv, true_and] <;> omega

-- Each triangle forces two picks. Their disjoint union exhausts the budget, so no
-- additional probe can cover an edge whose endpoints omit the same color.
private theorem toColor {n : ℕ} {es : Pairs} {S : Finset ℕ} (hc : S.card ≤ 2 * n)
    (hs : Hits (demands n es) S) : ∃ c, ColProper c es := by
  have chooseColor (u : ℕ) : ∃ k : Fin 3, u < n → ∀ j : Fin 3, j ≠ k → letter u j ∈ S := by
    by_cases hu : u < n
    · have h : Hits (triangle u) S := fun p hp =>
        hs p (List.mem_append_left _ (memTriangles.mpr ⟨u, hu, hp⟩))
      have h01 : letter u 0 ∈ S ∨ letter u 1 ∈ S := h (_, _) (by simp [triangle, letter])
      have h12 : letter u 1 ∈ S ∨ letter u 2 ∈ S := h (_, _) (by simp [triangle, letter])
      have h20 : letter u 2 ∈ S ∨ letter u 0 ∈ S := h (_, _) (by simp [triangle, letter])
      by_cases ha : letter u 0 ∈ S
      · rcases h12 with hb | hb
        · refine ⟨2, fun _ j hj => ?_⟩
          fin_cases j <;> simp_all
        · refine ⟨1, fun _ j hj => ?_⟩
          fin_cases j <;> simp_all
      · refine ⟨0, fun _ j hj => ?_⟩
        fin_cases j <;> simp_all
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c h using chooseColor
  have hsub : picks n c ⊆ S := by
    intro x hx
    obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact h u (Finset.mem_range.mp hu) j (Finset.mem_erase.mp hj).1
  have heq := Finset.eq_of_subset_of_card_le hsub (hc.trans (cardPicks n c).ge)
  rw [← heq] at hs
  refine ⟨c, ?_⟩
  intro e he hsame
  have hm : (letter e.1 (c e.1), letter e.2 (c e.1)) ∈ cross e.1 e.2 := by
    generalize c e.1 = k
    fin_cases k <;> simp [cross]
  have hhit := hs _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩))
  simp [memPicks, hsame] at hhit

private theorem correct {n : ℕ} {es : Pairs} (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    col3Dec (encodeE n es) = stringBarcodingDec (bitEncode (target n (demands n es))) := by
  have hr : ∀ p ∈ es, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  have hv := validDemands hr
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [and_iff_right hr, true_and, stringBarcodingDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed hv]
  constructor
  · rintro ⟨c, hc⟩
    exact fromHits hv (cardPicks n c).le (fromColor hr hc)
  · intro hf
    obtain ⟨S, hc, hs⟩ := toHits hv hf
    exact toColor hc hs

/-! ### Computing the canonical output encoding -/

-- A counter is represented by the length of a polynomial-time bit string. Only the
-- lengths matter, so concatenation implements addition.
private def Counter (f : Bits → ℕ) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x, (g x).length = f x

private theorem Counter.const (k : ℕ) : Counter (fun _ => k) :=
  ⟨_, polyConst (List.replicate k false), fun _ => List.length_replicate⟩

private theorem Counter.add {f g : Bits → ℕ} (hf : Counter f) (hg : Counter g) :
    Counter (fun x => f x + g x) := by
  obtain ⟨_, hp, he⟩ := hf
  obtain ⟨_, hq, hd⟩ := hg
  exact ⟨_, polyAppend hp hq, fun x => by rw [List.length_append, he, hd]⟩

private theorem Counter.scale {f : Bits → ℕ} (hf : Counter f) (k : ℕ) :
    Counter (fun x => k * f x) := by
  obtain ⟨g, hp, he⟩ := hf
  exact ⟨_, hp.comp (polySize (Polynomial.C k * Polynomial.X)), fun x => by
    simp only [Function.comp_apply, List.length_replicate, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, he]⟩

private def frameNat (n : ℕ) := delimit (bitEncode n)

private theorem Counter.frame {f : Bits → ℕ} (hf : Counter f) :
    IsPolyTime (fun x => frameNat (f x)) := by
  obtain ⟨g, hp, he⟩ := hf
  have h := hp.comp CardinalitySubsetSum.polyFramedLength
  change IsPolyTime (fun x => frameNat (g x).length) at h
  simpa only [he] using h

private theorem Counter.binary {f : Bits → ℕ} (hf : Counter f) :
    IsPolyTime (fun x => bitEncode (f x)) := by
  have h := hf.frame.comp polyFirstFrame
  have aux (n) : firstFrame (frameNat n) = bitEncode n := by
    simpa [frameNat] using firstFrame_delimit (bitEncode n) []
  simpa only [Function.comp_def, aux] using h

private theorem Counter.color {f : Bits → ℕ} (hf : Counter f) (k : Fin 3) :
    Counter (fun x => letter (f x) k) := (hf.scale 6).add (.const (2 * k.val))

-- Frame each pair as a two-letter word. The final pass can then append a tag
-- without decoding either letter; the tag index counts the remaining frames.
private def record (a b : ℕ) := delimit (frameNat a ++ frameNat b)

private def records (ds : Pairs) := ds.flatMap fun p => record p.1 p.2

private theorem recordsAppend (ds es : Pairs) :
    records (ds ++ es) = records ds ++ records es := List.flatMap_append

private theorem polyRecord {a b : Bits → ℕ} (ha : Counter a) (hb : Counter b) :
    IsPolyTime (fun x => record (a x) (b x)) := (polyAppend ha.frame hb.frame).comp polyDelimit

private theorem polyTriangles : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n, f (List.replicate n true) = records (triangles n) := by
  have h : Counter (fun x => x.tail.length) := ⟨_, polyTail, fun _ => rfl⟩
  refine polyPass (fun n => List.replicate n true) (fun n => records (triangles n)) List.tail
    (fun x => records (triangle x.tail.length)) polyTail ?_ (fun s => by simp) ?_
  · exact polyAppend (polyRecord (h.color 0) (h.color 1)) (polyAppend
      (polyRecord (h.color 1) (h.color 2)) (polyAppend (polyRecord (h.color 2) (h.color 0))
        (polyConst [])))
  · rintro (_ | n)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨n, by simp [List.replicate_succ], by simp,
        by simp [triangles, recordsAppend, List.replicate_succ]⟩

-- The graph encoding consists of unary fields, each terminated by a zero.
private def unaryStep (keep : Bool) (before b : Bool) : Bool × Bits :=
  (before && b, if (before && b && keep) || (!before && !keep) then [b] else [])

private def unaryPart (keep : Bool) := scan (unaryStep keep) (fun _ => []) true

private theorem unaryPartSpec (keep : Bool) (n : ℕ) (r : Bits) :
    unaryPart keep (List.replicate n true ++ false :: r) =
      if keep then List.replicate n true else r := by
  have after : scan (unaryStep keep) (fun _ => []) false r = if keep then [] else r := by
    induction r with
    | nil => simp [scan]
    | cons b r ih => cases keep <;> simp_all [scan, unaryStep]
  unfold unaryPart
  induction n with
  | zero => simp [scan, unaryStep, after]
  | succ n ih => cases keep <;> simp_all [List.replicate_succ, scan, unaryStep]

private theorem unaryPartLe (s : Bits) : (unaryPart false s).length ≤ s.length := by
  suffices ∀ b, (scan (unaryStep false) (fun _ => []) b s).length ≤ s.length from this true
  induction s with
  | nil => simp [scan]
  | cons a s ih =>
    intro b
    have := ih (b && a)
    simp only [scan, unaryStep, List.length_append, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem polyCrosses : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ es : Pairs, f (edgeBits es) = records (es.flatMap fun p => cross p.1 p.2) := by
  have hu : IsPolyTime (unaryPart true) := polyScan _ _ _
  have hr : IsPolyTime (unaryPart false) := polyScan _ _ _
  have a : Counter (fun x => (unaryPart true x).length) := ⟨_, hu, fun _ => rfl⟩
  have b : Counter (fun x => (unaryPart true (unaryPart false x)).length) :=
    ⟨_, hr.comp hu, fun _ => rfl⟩
  refine polyPass edgeBits (fun es => records (es.flatMap fun p => cross p.1 p.2))
    (unaryPart false ∘ unaryPart false)
    (fun x => records (cross (unaryPart true x).length (unaryPart true (unaryPart false x)).length))
    (hr.comp hr) ?_ (fun s => (unaryPartLe _).trans (unaryPartLe s)) ?_
  · exact polyAppend (polyRecord (a.color 0) (b.color 0)) (polyAppend
      (polyRecord (a.color 1) (b.color 1)) (polyAppend (polyRecord (a.color 2) (b.color 2))
        (polyConst [])))
  · rintro (_ | ⟨⟨u, v⟩, es⟩)
    · exact .inl ⟨rfl, rfl⟩
    · have hx : edgeBits ((u, v) :: es) = List.replicate u true ++
          false :: (List.replicate v true ++ false :: edgeBits es) := by
        simp [edgeBits, List.append_assoc]
      refine .inr ⟨es, ?_, ?_, ?_⟩
      · simp [hx, unaryPartSpec]
      · simp [hx]; omega
      · simp [hx, unaryPartSpec, recordsAppend]

private def countRecords (x : Bits) := (marks [false] x).length

private theorem countRecords_eq (ds : Pairs) : countRecords (records ds) = ds.length := by
  have e : records ds = ((ds.map fun p => frameNat p.1 ++ frameNat p.2).map delimit).flatten := by
    simp [records, record, List.flatMap_def, Function.comp_def]
  rw [countRecords, e, marks_frames, List.flatten_replicate_singleton, List.length_replicate,
    List.length_map]

private def tagged (x : Bits) : Bits :=
  let t := frameNat (tag (countRecords (afterFrame x)))
  delimit t ++ delimit (firstFrame x ++ t)

private def payload : Pairs → Bits
  | [] => []
  | (a, b) :: ds => tagged (records ((a, b) :: ds)) ++ payload ds

private theorem polyPayload : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ ds, f (records ds) = payload ds := by
  have h : Counter (fun x => countRecords (afterFrame x)) :=
    ⟨_, polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false])), fun _ => rfl⟩
  have ht := ((h.scale 2).add (.const 1)).frame
  refine polyPass records payload afterFrame tagged polyAfterFrame
    (polyAppend (ht.comp polyDelimit) ((polyAppend polyFirstFrame ht).comp polyDelimit))
    length_afterFrame_le ?_
  rintro (_ | ⟨⟨a, b⟩, ds⟩)
  · exact .inl ⟨rfl, rfl⟩
  · have hx : records ((a, b) :: ds) = delimit (frameNat a ++ frameNat b) ++ records ds := rfl
    refine .inr ⟨ds, by rw [hx, afterFrame_delimit], ?_, rfl⟩
    rw [hx, List.length_append, length_delimit]
    omega

private theorem payload_eq (ds : Pairs) : payload ds ++ [false] = bitEncode (words ds) := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    obtain ⟨a, b⟩ := p
    have hx : records ((a, b) :: ds) = delimit (frameNat a ++ frameNat b) ++ records ds := rfl
    rw [payload, List.append_assoc, ih, words, bitEncode_cons, bitEncode_cons]
    simp only [tagged, hx, afterFrame_delimit, firstFrame_delimit, countRecords_eq, frameNat,
      bitEncode_cons, List.append_assoc]
    simp only [show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]

private theorem polyTarget : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (target n (demands n es)) := by
  obtain ⟨t, ht, et⟩ := polyTriangles
  obtain ⟨e, he, ee⟩ := polyCrosses
  obtain ⟨w, hw, ew⟩ := polyPayload
  have hu : IsPolyTime (unaryPart true) := polyScan _ _ _
  have hr : IsPolyTime (unaryPart false) := polyScan _ _ _
  let d (x : Bits) := t (unaryPart true x) ++ e (unaryPart false x)
  have hd : IsPolyTime d := polyAppend (hu.comp ht) (hr.comp he)
  have ed (n es) : d (encodeE n es) = records (demands n es) := by
    simp [d, encodeE_eq, unaryPartSpec, et, ee, demands, recordsAppend]
  have N : Counter (fun x => (unaryPart true x).length) := ⟨_, hu, fun _ => rfl⟩
  have D : Counter (fun x => countRecords (d x)) :=
    ⟨_, hd.comp (polyBlocks [] (fun _ => []) (fun _ => [false])), fun _ => rfl⟩
  refine ⟨_, polyAppend ((N.scale 6).add (D.scale 2)).frame
    (polyPack (polyAppend (hd.comp hw) (polyConst [false])) (D.add (N.scale 2)).binary), ?_⟩
  intro n es
  have en : (unaryPart true (encodeE n es)).length = n := by simp [encodeE_eq, unaryPartSpec]
  simp only [Function.comp_apply, en, ed, countRecords_eq, ew, payload_eq]
  rfl

/-- **SAT reduces to STRING BARCODING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Lancia and Rizzi (2006); Rash and Gusfield (2002). -/
public theorem satDec_polyManyOneRed_stringBarcoding :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stringBarcodingDec := by
  obtain ⟨f, hf, he⟩ := polyTarget
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, ?_⟩
  intro x
  apply (satDec_eq_col3Dec_reduceCol x).trans
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Function.comp_apply, hx, he]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
