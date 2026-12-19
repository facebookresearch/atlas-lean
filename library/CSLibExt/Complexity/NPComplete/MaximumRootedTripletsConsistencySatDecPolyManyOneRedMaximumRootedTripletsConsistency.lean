/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to MAXIMUM ROOTED TRIPLETS CONSISTENCY

`satDec_polyManyOneRed_maximumRootedTripletsConsistency` uses the nested clusters
containing one fixed species to encode an ordering of the other species.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

section Helpers

private abbrev Edge := ℕ × ℕ
private abbrev T := ℕ × ℕ × ℕ
private def a (i : ℕ) := 2 * (i + 1)
private def b (i : ℕ) := 2 * (i + 1) + 1
private def pick (i : ℕ) : T := (0, a i, b i)
private def cross (e : Edge) : T := (0, b e.1, a e.2)
private def back (e : Edge) : T := cross e.swap
private def vs (n : ℕ) := (List.range n).reverse
private def output (k n : ℕ) (es : List Edge) : MaximumRootedTripletsConsistencyInstance :=
  (4 * (n + 1), (vs n).map pick ++ es.map cross ++ es.map back, k + 2 * es.length)

private theorem valid {es : List Edge} {n : ℕ} (nd : es.Nodup)
    (lt : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (k : ℕ) : WellFormed (output k n es) := by
  have inj : Function.Injective cross := by
    rintro ⟨i, j⟩ ⟨u, v⟩ h
    simp [cross, a, b] at h ⊢
    omega
  have sep (i : ℕ) (e : Edge) : pick i ≠ cross e := by
    simp [pick, cross, a, b]
    omega
  refine ⟨by simp [output], ?_, ?_⟩
  · intro t ht
    simp only [output, List.mem_append, List.mem_map, vs, List.mem_reverse,
      List.mem_range] at ht
    rcases ht with ((⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · simp [pick, output, a, b]
      omega
    · have := lt e he
      simp [cross, output, a, b]
      omega
    · have := lt e he
      simp [back, cross, output, a, b]
      omega
  · have hp : Function.Injective pick := by
      intro i j h
      simpa [pick, a, b] using h
    change ((vs n).map pick ++ es.map cross ++ es.map back).Nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨(List.nodup_reverse.mpr List.nodup_range).map hp, nd.map inj, ?_⟩,
      nd.map (inj.comp Prod.swap_injective), ?_⟩
    · rintro t ht u hu rfl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨e, _, h⟩ := List.mem_map.mp hu
      exact sep i e h.symm
    · rintro t ht u hu rfl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
        exact sep i _ hi
      · obtain ⟨f, hf, h⟩ := List.mem_map.mp h
        have eq : f = e.swap := inj h
        have h₁ := (lt e he).1
        have h₂ := (lt f hf).1
        rw [eq] at h₂
        exact h₁.asymm h₂

private def shows (H : Finset (Finset ℕ)) (t : T) :=
  DisplaysTriplet H ⟨t.1, t.2.1, t.2.2⟩

private theorem chain {H : Finset (Finset ℕ)} {S : Finset ℕ} (h : IsHierarchy S H)
    {i j k : ℕ} (x : shows H (0, i, j)) (y : shows H (0, j, k)) : shows H (0, i, k) := by
  obtain ⟨C, hc, hz, hi, hj⟩ := x
  obtain ⟨D, hd, hz', hj', hk⟩ := y
  rcases h.2.2.2 C hc D hd with h | h | h
  · exact ⟨D, hd, hz', h hi, hk⟩
  · exact (hj (h hj')).elim
  · exact (Finset.disjoint_left.mp h hz hz').elim

private def free (es : List Edge) (s : Finset ℕ) :=
  ∀ e ∈ es, e.1 ∈ s → e.2 ∉ s

private theorem countSplit (p : Edge → Bool) (l : List Edge) :
    (l.filter p).length + (l.filter fun e => !(p e)).length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : p e <;> simp [h] <;> omega

private theorem extract {k n : ℕ} {es : List Edge}
    (h : MaximumRootedTripletsConsistencyFeasible (output k n es)) :
    ∃ s : Finset ℕ, (∀ i ∈ s, i < n) ∧ s.card = k ∧ free es s := by
  classical
  obtain ⟨H, hh, R, hr, hk, hd⟩ := h
  let p (t : T) := decide (shows H t)
  let u := (vs n).filter (p ∘ pick)
  let l := es.filter (fun e => !(p (cross e)))
  let r := es.filter (fun e => !(p (back e)))
  let s := u.toFinset \ (l.toFinset.image Prod.fst ∪ r.toFinset.image Prod.fst)
  have le : k ≤ s.card := by
    have hR : R.filter p = R := List.filter_eq_self.mpr fun t ht =>
      decide_eq_true (show shows H t from hd t ht)
    have hl := (hr.filter p).length_le
    rw [hR] at hl
    simp only [output, List.filter_append, List.filter_map, List.length_append,
      List.length_map] at hl
    change k + 2 * es.length ≤ R.length at hk
    have hu : u.toFinset.card = u.length :=
      List.toFinset_card_of_nodup ((List.nodup_reverse.mpr List.nodup_range).filter _)
    have hs := Finset.le_card_sdiff (l.toFinset.image Prod.fst ∪ r.toFinset.image Prod.fst)
      u.toFinset
    have hb := (Finset.card_union_le (l.toFinset.image Prod.fst)
      (r.toFinset.image Prod.fst)).trans (Nat.add_le_add
        (Finset.card_image_le.trans (List.toFinset_card_le _))
        (Finset.card_image_le.trans (List.toFinset_card_le _)))
    have h₁ := countSplit (p ∘ cross) es
    have h₂ := countSplit (p ∘ back) es
    simp only [s, u, l, r, Function.comp_def] at *
    omega
  obtain ⟨w, hw, hc⟩ := Finset.exists_subset_card_eq le
  have mem (i : ℕ) (hi : i ∈ w) : i < n ∧ shows H (pick i) := by
    have := (Finset.mem_sdiff.mp (hw hi)).1
    simpa [u, vs, p] using this
  refine ⟨w, fun i hi => (mem i hi).1, hc, ?_⟩
  intro e he hi hj
  have hn := (Finset.mem_sdiff.mp (hw hi)).2
  have hc' : shows H (cross e) := by
    by_contra hx
    exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, by simp [l, he, p, hx], rfl⟩))
  have hb : shows H (back e) := by
    by_contra hx
    exact hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, by simp [r, he, p, hx], rfl⟩))
  obtain ⟨_, _, _, hy, hn'⟩ :=
    chain hh (chain hh (chain hh (mem _ hi).2 hc') (mem _ hj).2) hb
  exact hn' hy

private theorem buildTree {k n : ℕ} {es : List Edge}
    (lt : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    {s : Finset ℕ} (bound : ∀ i ∈ s, i < n) (card : s.card = k) (ok : free es s) :
    MaximumRootedTripletsConsistencyFeasible (output k n es) := by
  let X := Finset.range (4 * (n + 1))
  let rank (x : ℕ) := if x = 0 then 0 else if x % 2 = 0 then
    (if x / 2 - 1 ∈ s then 1 else 3) else (if x / 2 - 1 ∈ s then 2 else 0)
  let C (x : ℕ) := X.filter fun y => rank y ≤ rank x
  let H := insert X (X.image C ∪ X.image ({·}))
  have hz : 0 ∈ X := by simp [X]
  have Hh : IsHierarchy X H := by
    apply isHierarchy_completion ⟨0, hz⟩
    · intro D hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩, Finset.filter_subset _ _⟩
    · intro D hd E he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
      have sub (i j : ℕ) (h : rank i ≤ rank j) : C i ⊆ C j := by
        intro z hZ
        exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hZ).imp_right (fun l => l.trans h))
      exact (le_total (rank x) (rank y)).imp (sub x y) (fun h => Or.inl (sub y x h))
  have showLt (x y : ℕ) (hx : x ∈ X) (h : rank x < rank y) : shows H (0, x, y) := by
    refine ⟨C x, Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x, hx, rfl⟩)), Finset.mem_filter.mpr ⟨hz, ?_⟩,
      Finset.mem_filter.mpr ⟨hx, le_rfl⟩, fun hy => h.not_ge (Finset.mem_filter.mp hy).2⟩
    simp [rank]
  have ra (i : ℕ) : rank (a i) = if i ∈ s then 1 else 3 := by
    simp [rank, a]
  have rb (i : ℕ) : rank (b i) = if i ∈ s then 2 else 0 := by
    simp [rank, b, show (2 * (i + 1) + 1) / 2 = i + 1 by omega]
  have edge (i j : ℕ) (hi : i < n) (h : i ∈ s → j ∉ s) : shows H (cross (i, j)) := by
    apply showLt (b i) (a j) (by simp [X, b]; omega)
    rw [ra, rb]
    split_ifs <;> first | decide | exact (h (by assumption) (by assumption)).elim
  let w := (vs n).filter (fun i => decide (i ∈ s))
  have hw : w.toFinset = s := by
    ext i
    simp [w, vs, and_iff_right_of_imp (bound i)]
  have cw : w.length = k := by
    rw [← List.toFinset_card_of_nodup (show w.Nodup from
      (List.nodup_reverse.mpr List.nodup_range).filter _), hw, card]
  refine ⟨H, Hh, w.map pick ++ es.map cross ++ es.map back,
    ((List.filter_sublist.map pick).append_right _).append_right _, ?_, ?_⟩
  · simp [output, cw]
    omega
  intro t ht
  simp only [List.mem_append, List.mem_map] at ht
  rcases ht with ((⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
  · have hs := hw ▸ (List.mem_toFinset.mpr hi : i ∈ w.toFinset)
    apply showLt (a i) (b i) (by have := bound i hs; simp [X, a]; omega)
    simp [ra, rb, hs]
  · exact edge _ _ ((lt e he).1.trans (lt e he).2) (ok e he)
  · exact edge _ _ (lt e he).2 (fun hj hi => ok e he hi hj)

private theorem marked_sub (ps : List Edge) (bs : List Bool) :
    (markedEdges ps bs).Sublist ps := by
  induction ps generalizing bs with
  | nil => simp [markedEdges]
  | cons e ps ih =>
    cases bs with
    | nil => simp [markedEdges]
    | cons b bs =>
      cases b
      · simpa [markedEdges] using (ih bs).cons e
      · simpa [markedEdges] using (ih bs).cons_cons e

private theorem conflict {n : ℕ} {bs : List Bool} (len : bs.length = (pairs n).length)
    {i j : ℕ} (h : i < j) (hj : j < n) :
    (i, j) ∈ edgesOfBits n bs ↔ adjBits n bs i j = true := by
  have keys : ((pairs n).zip bs).map Prod.fst = pairs n := List.map_fst_zip len.ge
  have val (b : Bool) (hb : ((i, j), b) ∈ (pairs n).zip bs) : adjBits n bs i j = b := by
    rw [adjBits, min_eq_left h.le, max_eq_right h.le,
      KGVerify.lookup_of_mem (by rw [keys]; exact pairs_nodup n) hb]
    rfl
  have hm : (i, j) ∈ ((pairs n).zip bs).map Prod.fst := keys.symm ▸ mem_pairs.mpr ⟨h, hj⟩
  obtain ⟨⟨e, b⟩, he, eq : e = (i, j)⟩ := List.mem_map.mp hm
  subst e
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, c⟩, hp, hc⟩
    cases c with
    | false => cases hc
    | true =>
      obtain rfl : p = (i, j) := Option.some.inj hc
      exact val true hp
  · intro ht
    obtain rfl := (val b he).symm.trans ht
    exact ⟨_, he, rfl⟩

private theorem correct {k n : ℕ} {bs : List Bool} (len : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) =
      maximumRootedTripletsConsistencyDec (bitEncode (output k n (edgesOfBits n bs))) := by
  classical
  have sub : (edgesOfBits n bs).Sublist (pairs n) := marked_sub (pairs n) bs
  have lt (e : Edge) (he : e ∈ edgesOfBits n bs) : e.1 < e.2 ∧ e.2 < n :=
    mem_pairs.mp (sub.subset he)
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right len,
    maximumRootedTripletsConsistencyDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (valid ((pairs_nodup n).sublist sub) lt k)]
  constructor
  · rintro ⟨s, hs⟩
    let em : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    apply buildTree lt (s := s.map em) _ (by simpa using hs.card_eq)
    · intro e he hi hj
      obtain ⟨i, hi', ei⟩ := Finset.mem_map.mp hi
      obtain ⟨j, hj', ej⟩ := Finset.mem_map.mp hj
      have hij : i.val < j.val := show em i < em j by rw [ei, ej]; exact (lt e he).1
      apply hs.isIndepSet hi' hj' (fun eq => hij.ne (congrArg Fin.val eq))
      exact ⟨fun eq => hij.ne (congrArg Fin.val eq), (conflict len hij j.isLt).mp
        (show (em i, em j) ∈ edgesOfBits n bs by rw [ei, ej]; exact he)⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact i.isLt
  · intro h
    obtain ⟨s, bd, card, fr⟩ := extract h
    have rng : (s : Set ℕ) ⊆ Set.range (Fin.val : Fin n → ℕ) :=
      fun i hi => ⟨⟨i, bd i hi⟩, rfl⟩
    refine ⟨s.preimage Fin.val (Fin.val_injective (n := n)).injOn, ?_⟩
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, ?_⟩
    · intro i hi j hj ne adj
      have hi' := Finset.mem_preimage.mp hi
      have hj' := Finset.mem_preimage.mp hj
      rcases lt_or_gt_of_ne (fun h : i.val = j.val => ne (Fin.ext h)) with l | l
      · exact fr _ ((conflict len l j.isLt).mpr adj.2) hi' hj'
      · exact fr _ ((conflict len l i.isLt).mpr (adjBits_comm _ _ _ _ ▸ adj.2)) hj' hi'
    · simpa only [Finset.card_preimage, Finset.filter_true_of_mem (fun v hv => rng hv)] using card

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open CliqueReduction (isPolyTime_cliqueToDensest)

private abbrev Bits := List Bool

private theorem pairCode {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (x : α) (y : β) :
    bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl

private theorem appendCode {α : Type} [MetaMathlibExt.BitstringEncoding α] (x y : List α) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

-- Double framing pays for duplicating an endpoint in a vertex triplet.
private def step (f : Bits → Bits) (x : Bits) : Bits :=
  let z := firstFrame (firstFrame x)
  if z.isEmpty then x else
    delimit (delimit (afterFrame z)) ++ (afterFrame x ++ f (firstFrame z))

private def emit (f : Bits → Bits) (x : Bits) : Bits :=
  let y := delimit (delimit x)
  afterFrame ((step f)^[3 * y.length + 1] y)

private theorem polyEmit {f : Bits → Bits} (hf : IsPolyTime f)
    (hl : ∀ p, (f p).length ≤ 8 * p.length + 20) : IsPolyTime (emit f) := by
  have pid : IsPolyTime (fun x : Bits => x) := by
    have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
    convert h using 2 with x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ← ih]
  have h := polyFirstFrame.comp polyFirstFrame
  have hs : IsPolyTime (step f) :=
    polyIte (h.comp polyIsEmpty) pid
      (polyPack ((h.comp polyAfterFrame).comp polyDelimit)
        (polyAppend polyAfterFrame ((h.comp polyFirstFrame).comp hf)))
  have it := hs.iterate 69 (by
    intro x
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [step]
    split
    · omega
    · simp only [List.length_append, length_delimit]
      have := length_frames x
      have := length_frames (firstFrame x)
      have := length_frames (firstFrame (firstFrame x))
      have := hl (firstFrame (firstFrame (firstFrame x)))
      omega)
  have ht := ((polyDelimit.comp polyDelimit).comp it).comp polyAfterFrame
  simp only [Function.comp_def, length_bitEncode_bits] at ht
  exact ht

private theorem emit_eq {α : Type} (f : Bits → Bits) (s : α → Edge) (g : α → T)
    (src : List α) (hg : ∀ x ∈ src, f (bitEncode (s x)) = delimit (bitEncode (g x))) :
    emit f (bitEncode (src.map s)) = bitEncode (src.map g) := by
  have loop (l : List α) (hl : ∀ x ∈ l, f (bitEncode (s x)) = delimit (bitEncode (g x)))
      (out : Bits) (m : ℕ) (hm : (bitEncode (l.map s)).length ≤ m) :
      afterFrame ((step f)^[m] (delimit (delimit (bitEncode (l.map s))) ++ out)) =
        out ++ bitEncode (l.map g) := by
    induction l generalizing out m with
    | nil =>
      have eq : bitEncode (([] : List α).map s) = [] := rfl
      have fixed : step f (delimit (delimit []) ++ out) = delimit (delimit []) ++ out := by
        simp [step, show firstFrame (delimit []) = [] from rfl]
      rw [eq, Function.iterate_fixed fixed, afterFrame_delimit]
      exact (List.append_nil out).symm
    | cons x l ih =>
      rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit] at hm
      cases m with
      | zero => omega
      | succ m =>
        have peel (y : Bits) : firstFrame (delimit y) = y := by
          simpa using firstFrame_delimit y []
        have ne : (delimit (bitEncode (s x)) ++ bitEncode (l.map s)).isEmpty = false := by
          cases h : bitEncode (s x) <;> rfl
        have hx := hl x (by simp)
        rw [Function.iterate_succ_apply, List.map_cons, bitEncode_cons]
        simp only [step, firstFrame_delimit, peel, ne, Bool.false_eq_true, ↓reduceIte,
          afterFrame_delimit, hx, List.map_cons, bitEncode_cons]
        rw [ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ _ (by omega), List.append_assoc]
  have h := loop src hg [] (3 * (delimit (delimit (bitEncode (src.map s)))).length + 1)
    (by simp only [length_delimit]; omega)
  simpa only [List.append_nil, List.nil_append, emit] using h

private def cell (v rev : Bool) (x : Bits) : Bits :=
  let i := firstFrame x
  let j := afterFrame x
  let y := if v then false :: j else true :: (if rev then j else i)
  let z := if v then true :: j else false :: (if rev then i else j)
  delimit (delimit [] ++ (delimit y ++ z))

private theorem polyCell (v rev : Bool) : IsPolyTime (emit (cell v rev)) := by
  apply polyEmit
  · cases v <;> cases rev <;>
      exact (polyPack (polyConst []) (polyPack
        (polyAppend (polyConst [_]) (by first | exact polyFirstFrame | exact polyAfterFrame))
        (polyAppend (polyConst [_]) (by first | exact polyFirstFrame | exact polyAfterFrame)))).comp
          polyDelimit
  · intro x
    have := length_frames x
    cases v <;> cases rev <;> simp [cell, length_delimit] <;> omega

private theorem aCode (i : ℕ) : bitEncode (a i) = false :: bitEncode (i + 1) := by
  change Computability.encodeNat (2 * (i + 1)) = _
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega),
    decide_eq_false (by omega), show 2 * (i + 1) / 2 = i + 1 by omega]
  rfl

private theorem bCode (i : ℕ) : bitEncode (b i) = true :: bitEncode (i + 1) := by
  change Computability.encodeNat (2 * (i + 1) + 1) = _
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega),
    decide_eq_true (by omega), show (2 * (i + 1) + 1) / 2 = i + 1 by omega]
  rfl

private def readStep (u v : Bits) (w : Bool → Bits) :
    Option Bool → Bool → Option Bool × Bits
  | none, b => (none, w b)
  | some false, true => (some false, u)
  | some false, false => (some true, [])
  | some true, true => (some true, v)
  | some true, false => (none, [])

private def readKG (u v : Bits) (w : Bool → Bits) :=
  scan (readStep u v w) (fun _ => []) (some false)

private theorem read_eq (u v : Bits) (w : Bool → Bits) (k n : ℕ) (bs : Bits) :
    readKG u v w (encodeKG k n bs) =
      (List.replicate k u).flatten ++ (List.replicate n v).flatten ++ bs.flatMap w := by
  have tail (l : Bits) : scan (readStep u v w) (fun _ => []) none l = l.flatMap w := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, readStep, ih]
  have mid : scan (readStep u v w) (fun _ => []) (some true)
      (List.replicate n true ++ false :: bs) =
      (List.replicate n v).flatten ++ bs.flatMap w := by
    induction n with
    | zero => simpa [scan, readStep] using tail bs
    | succ n ih => simp [List.replicate_succ, scan, readStep, ih]
  unfold readKG encodeKG
  induction k with
  | zero => simpa [scan, readStep] using mid
  | succ k ih => simp [List.replicate_succ, scan, readStep, ih]

private def graph (v : Bool) (x : Bits) : Bits :=
  cliqueToDensest ([false, true] ++ readKG [] [true] (fun _ => []) x ++ [false] ++
    readKG [] [v] (fun b => [!v && b]) x)

private def edges (v : Bool) (x : Bits) : Bits := firstFrame (afterFrame (graph v x))

private theorem polyGraph (v : Bool) : IsPolyTime (graph v) :=
  (polyAppend (polyAppend (polyAppend (polyConst [false, true])
    (polyScan (readStep [] [true] (fun _ => [])) (fun _ => []) (some false)))
    (polyConst [false])) (polyScan (readStep [] [v] (fun b => [!v && b]))
      (fun _ => []) (some false))).comp isPolyTime_cliqueToDensest

private def star (i : ℕ) : Edge := (0, i + 1)
private def shift (e : Edge) : Edge := (e.1 + 1, e.2 + 1)

private theorem mask (v : Bool) (xs ys : List Edge) (bs : Bits)
    (len : bs.length = ys.length) :
    markedEdges (xs ++ ys) (List.replicate xs.length v ++ bs.map (fun b => !v && b)) =
      if v then xs else markedEdges ys bs := by
  induction xs with
  | nil =>
    cases v
    · simp
    · induction ys generalizing bs with
      | nil => simp [markedEdges]
      | cons e ys ih =>
        cases bs with
        | nil => simp at len
        | cons b bs =>
          have h := ih bs (by simpa using len)
          simpa [markedEdges] using h
  | cons e xs ih =>
    cases v <;> simpa [List.replicate_succ, markedEdges] using ih

private theorem shift_mark (ps : List Edge) (bs : Bits) :
    markedEdges (ps.map shift) bs = (markedEdges ps bs).map shift := by
  induction ps generalizing bs with
  | nil => simp [markedEdges]
  | cons e ps ih =>
    cases bs with
    | nil => simp [markedEdges]
    | cons b bs =>
      have h := ih bs
      cases b <;> simpa [markedEdges] using h

private theorem graph_eq (v : Bool) (k n : ℕ) (bs : Bits) (len : bs.length = (pairs n).length) :
    graph v (encodeKG k n bs) = bitEncode (n + 1,
      if v then (vs n).map star else (edgesOfBits n bs).map shift, (0 : ℕ), (0 : ℕ)) := by
  have emp (l : Bits) : l.flatMap (fun _ => ([] : Bits)) = [] := by simp
  have sing (l : Bits) (f : Bool → Bool) :
      l.flatMap (fun b => [f b]) = l.map f := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.flatMap_cons, ih]
  have rep (m : ℕ) (b : Bool) : (List.replicate m [b]).flatten = List.replicate m b := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  let bits := List.replicate n v ++ bs.map (fun b => !v && b)
  have h : graph v (encodeKG k n bs) = cliqueToDensest (encodeKG 0 (n + 1) bits) := by
    rw [graph, read_eq, read_eq]
    simp [rep, emp, sing, bits, encodeKG, List.replicate_succ]
  have bl : bits.length = (pairs (n + 1)).length := by
    simp [bits, length_pairs_succ, len, Nat.add_comm]
  have hm := mask v ((vs n).map star) ((pairs n).map shift) bs (by simpa using len)
  rw [List.length_map, show (vs n).length = n by simp [vs], shift_mark] at hm
  rw [h, cliqueToDensest, decodeKG_encodeKG]
  dsimp only
  simp only [bl, ↓reduceIte]
  rw [edgesOfBits, KGVerify.pairs_succ]
  change bitEncode (n + 1, markedEdges ((vs n).map star ++ (pairs n).map shift) bits,
    (0 : ℕ), (0 : ℕ)) = _
  rw [show markedEdges ((vs n).map star ++ (pairs n).map shift) bits = _ from hm]
  rfl

private theorem edgeCode (x y : ℕ) :
    bitEncode ((x, y) : Edge) = delimit (bitEncode x) ++ bitEncode y := rfl

private theorem tripleCode (x y z : ℕ) :
    bitEncode ((x, y, z) : T) = delimit (bitEncode x) ++ (delimit (bitEncode y) ++ bitEncode z) :=
  rfl

private theorem zeroCode : bitEncode (0 : ℕ) = [] := rfl

private theorem pickCell (i : ℕ) :
    cell true false (bitEncode (star i)) = delimit (bitEncode (pick i)) := by
  simp only [cell, star, pick, edgeCode, tripleCode, afterFrame_delimit, aCode, bCode, zeroCode,
    ↓reduceIte]

private theorem crossCell (e : Edge) :
    cell false false (bitEncode (shift e)) = delimit (bitEncode (cross e)) := by
  simp only [cell, shift, cross, edgeCode, tripleCode, firstFrame_delimit, afterFrame_delimit,
    aCode, bCode, zeroCode, Bool.false_eq_true, ↓reduceIte]

private theorem backCell (e : Edge) :
    cell false true (bitEncode (shift e)) = delimit (bitEncode (back e)) := by
  simp only [cell, shift, back, cross, Prod.fst_swap, Prod.snd_swap, edgeCode, tripleCode,
    firstFrame_delimit, afterFrame_delimit, aCode, bCode, zeroCode, Bool.false_eq_true,
    ↓reduceIte]

private def twice (b : Bool) : Bits := if b then [true, true] else []

private theorem twice_mark (ps : List Edge) (bs : Bits) (h : bs.length ≤ ps.length) :
    bs.flatMap twice = List.replicate (2 * (markedEdges ps bs).length) true := by
  induction ps generalizing bs with
  | nil =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    rfl
  | cons e ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hb := ih bs (by simpa using h)
      cases b
      · have hm : markedEdges (e :: ps) (false :: bs) = markedEdges ps bs := by
          simp [markedEdges]
        rw [List.flatMap_cons, hb, hm]
        rfl
      · have hm : markedEdges (e :: ps) (true :: bs) = e :: markedEdges ps bs := by
          simp [markedEdges]
        rw [List.flatMap_cons, hb, hm, List.length_cons,
          show 2 * ((markedEdges ps bs).length + 1) = 2 * (markedEdges ps bs).length + 1 + 1 by
            omega, List.replicate_succ, List.replicate_succ]
        rfl

private def bound (x : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (cliqueToDensest
    (readKG [true] [] twice x ++ [false, false]))))

private theorem bound_eq (k n : ℕ) (bs : Bits) (len : bs.length = (pairs n).length) :
    bound (encodeKG k n bs) = bitEncode (k + 2 * (edgesOfBits n bs).length) := by
  have rep (m : ℕ) : (List.replicate m [true]).flatten = List.replicate m true := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  have emp (m : ℕ) : (List.replicate m ([] : Bits)).flatten = [] := by simp
  have h : readKG [true] [] twice (encodeKG k n bs) ++ [false, false] =
      encodeKG (k + 2 * (edgesOfBits n bs).length) 0 [] := by
    rw [read_eq, rep, emp, twice_mark (pairs n) bs len.le, edgesOfBits, encodeKG,
      List.replicate_add]
    simp
  rw [bound, h, cliqueToDensest, decodeKG_encodeKG]
  dsimp only
  simp only [show ([] : Bits).length = (pairs 0).length from rfl, ↓reduceIte, pairCode,
    afterFrame_delimit, firstFrame_delimit]

private def body (x : Bits) : Bits :=
  delimit (false :: false :: firstFrame (graph true x)) ++
    (delimit (emit (cell true false) (edges true x) ++ (emit (cell false false) (edges false x) ++
      emit (cell false true) (edges false x))) ++ bound x)

private def reduce (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then bitEncode ((0 : ℕ), ([] : List T), (0 : ℕ)) else body x

private theorem polyBound : IsPolyTime bound :=
  ((((polyAppend (polyScan (readStep [true] [] twice) (fun _ => []) (some false))
    (polyConst [false, false])).comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp
      polyAfterFrame).comp polyFirstFrame

private theorem polyEdges (v : Bool) : IsPolyTime (edges v) :=
  ((polyGraph v).comp polyAfterFrame).comp polyFirstFrame

private theorem polyReduce : IsPolyTime reduce := by
  have hb : IsPolyTime body :=
    polyPack (polyAppend (polyConst [false, false]) ((polyGraph true).comp polyFirstFrame))
      (polyPack (polyAppend ((polyEdges true).comp (polyCell true false))
        (polyAppend ((polyEdges false).comp (polyCell false false))
          ((polyEdges false).comp (polyCell false true)))) polyBound)
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst _) hb

private theorem fourCode (n : ℕ) :
    bitEncode (4 * (n + 1)) = false :: false :: bitEncode (n + 1) := by
  change Computability.encodeNat (4 * (n + 1)) = false :: false :: Computability.encodeNat (n + 1)
  rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega),
    MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega),
    decide_eq_false (by omega), decide_eq_false (by omega),
    show 4 * (n + 1) / 2 / 2 = n + 1 by omega]

private theorem reduce_eq (k n : ℕ) (bs : Bits) (len : bs.length = (pairs n).length) :
    reduce (encodeKG k n bs) = bitEncode (output k n (edgesOfBits n bs)) := by
  have hc : cliqueToDensest (encodeKG k n bs) =
      bitEncode (n, edgesOfBits n bs, k, k.choose 2) := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    dsimp only
    simp only [len, ↓reduceIte]
  have ne : (cliqueToDensest (encodeKG k n bs)).isEmpty = false := by
    rw [hc, pairCode]
    cases bitEncode n <;> rfl
  have gt := graph_eq true k n bs len
  have gf := graph_eq false k n bs len
  simp only [↓reduceIte, Bool.false_eq_true] at gt gf
  have et : edges true (encodeKG k n bs) = bitEncode ((vs n).map star) := by
    rw [edges, gt, pairCode, pairCode, afterFrame_delimit, firstFrame_delimit]
  have ef : edges false (encodeKG k n bs) = bitEncode ((edgesOfBits n bs).map shift) := by
    rw [edges, gf, pairCode, pairCode, afterFrame_delimit, firstFrame_delimit]
  have ft : firstFrame (graph true (encodeKG k n bs)) = bitEncode (n + 1) := by
    rw [gt, pairCode, firstFrame_delimit]
  rw [reduce, ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [body, ft, et, ef, bound_eq k n bs len,
    emit_eq _ star pick _ (fun i _ => pickCell i),
    emit_eq _ shift cross _ (fun e _ => crossCell e),
    emit_eq _ shift back _ (fun e _ => backCell e), output, pairCode, pairCode, appendCode,
    appendCode, fourCode, List.append_assoc]

private theorem dec_none :
    maximumRootedTripletsConsistencyDec (bitEncode ((0 : ℕ), ([] : List T), (0 : ℕ))) = false := by
  rw [maximumRootedTripletsConsistencyDec, bitDecode_bitEncode]
  simp [WellFormed]

private theorem decide_eq (x : Bits) :
    indSetDec x = maximumRootedTripletsConsistencyDec (reduce x) := by
  cases hx : decodeKG x with
  | none =>
    have hc : cliqueToDensest x = [] := by rw [cliqueToDensest, hx]
    rw [indSetDec, kgDec_of_decodeKG_eq_none hx, reduce, hc]
    simp only [List.isEmpty_nil, ↓reduceIte, dec_none]
  | some v =>
    obtain ⟨k, n, bs⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst hx
    by_cases len : bs.length = (pairs n).length
    · rw [reduce_eq k n bs len]
      exact correct len
    · have hc : cliqueToDensest (encodeKG k n bs) = [] := by
        rw [cliqueToDensest, decodeKG_encodeKG]
        dsimp only
        simp only [len, ↓reduceIte]
      have hi : indSetDec (encodeKG k n bs) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [indSetDec, kgDec_encodeKG_eq_true] at h
        exact len h.1
      rw [hi, reduce, hc]
      simp only [List.isEmpty_nil, ↓reduceIte, dec_none]

end Helpers

/-- **SAT reduces to MAXIMUM ROOTED TRIPLETS CONSISTENCY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Jansson (2001); Bryant (1997); Wu (2004). -/
public theorem satDec_polyManyOneRed_maximumRootedTripletsConsistency :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumRootedTripletsConsistencyDec
    := (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
      ⟨reduce, polyReduce, decide_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency
