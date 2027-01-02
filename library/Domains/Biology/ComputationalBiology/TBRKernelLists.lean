/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# List programs for the TBR kernel

Polynomial-time operations on lists of taxa.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-! ### The programs -/

/- Remove the taxon `x` from a list of taxa and close the gap in the numbering. -/
def delList (x : ℕ) (S : List ℕ) : List ℕ :=
  S.flatMap fun z => if decide (z = x) then [] else if decide (z < x) then [z] else [z - 1]

/- Equality test for lists of naturals. -/
def eqL (S S' : List ℕ) : Bool :=
  decide (S.length = S'.length) &&
    decide (((S.zip S').flatMap fun p => if decide (p.1 = p.2) then [] else [true]).length = 0)

/- Membership test for a list of naturals in a list of such lists. -/
def memL (S : List ℕ) (l : List (List ℕ)) : Bool :=
  decide (0 < (l.flatMap fun S' => if eqL S S' then [true] else []).length)

/- Restrict splits to the taxa other than `x` (out of `m`), renumbered, dropping those that
become empty or full. -/
def delSplits (m x : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  l.flatMap fun S => if decide ((delList x S).length = 0) || decide ((delList x S).length = m - 1)
    then [] else [delList x S]

/- The first element of the first two-element member of `l` that `l'` also lists, as a list
with at most one element. -/
def cherryXs (l l' : List (List ℕ)) : List ℕ :=
  ((l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else []).take 1).flatMap
    fun S => S.take 1

/- The cherry step on split instances: delete the first taxon of a common two-element split. -/
def cherryStep (s : ℕ × List (List ℕ) × List (List ℕ) × ℕ) :
    Bool × (ℕ × List (List ℕ) × List (List ℕ) × ℕ) :=
  if decide ((cherryXs s.2.1 s.2.2.1).length = 0) then (false, s) else
    (true, (s.1 - 1, (cherryXs s.2.1 s.2.2.1).flatMap fun x => delSplits s.1 x s.2.1,
      (cherryXs s.2.1 s.2.2.1).flatMap fun x => delSplits s.1 x s.2.2.1, s.2.2.2))

/-! ### Their meaning -/

theorem eqL_iff (S S' : List ℕ) : eqL S S' = true ↔ S = S' := by
  constructor
  · intro h
    simp only [eqL, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
      List.flatMap_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h
    obtain ⟨hl, hz⟩ := h
    refine List.ext_getElem hl fun n h₁ h₂ => ?_
    have := hz (S[n], S'[n]) (by
      rw [List.mem_iff_getElem]
      exact ⟨n, by simp [h₁, h₂], by simp⟩)
    simpa using this
  · rintro rfl
    simp only [eqL, Bool.and_eq_true, decide_eq_true_eq, true_and, List.length_eq_zero_iff,
      List.flatMap_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
    simp

theorem memL_iff (S : List ℕ) (l : List (List ℕ)) : memL S l = true ↔ S ∈ l := by
  simp only [memL, decide_eq_true_eq, List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff,
    ite_eq_right_iff, reduceCtorEq, imp_false, not_forall, not_not, eqL_iff, exists_prop,
    exists_eq_right']

theorem mem_delList {x z : ℕ} {S : List ℕ} :
    z ∈ delList x S ↔ ∃ w ∈ S, w ≠ x ∧ z = if w < x then w else w - 1 := by
  simp only [delList, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hz⟩
    by_cases h1 : w = x
    · simp [h1] at hz
    · by_cases h2 : w < x
      · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hz
        exact ⟨w, hw, h1, by simp [h2, hz]⟩
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hz
        exact ⟨w, hw, h1, by simp [h2, hz]⟩
  · rintro ⟨w, hw, h1, rfl⟩
    refine ⟨w, hw, ?_⟩
    by_cases h2 : w < x <;> simp [h1, h2]

/-! ### Their running time -/

theorem polyRaw_delList : PolyRaw (fun p : ℕ × List ℕ => delList p.1 p.2) := by
  have hz : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => q.2) := PolyRaw.snd
  have hx : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => q.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have heq : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => decide (q.2 = q.1.1)) :=
    PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.2, q.1.1)) (PolyRaw.pair hz hx)
      PolyRaw.natEq
  have hlt : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => decide (q.2 < q.1.1)) :=
    PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.2, q.1.1)) (PolyRaw.pair hz hx)
      PolyRaw.natLt
  have hpred : PolyRaw (fun q : (ℕ × List ℕ) × ℕ => q.2 - 1) :=
    PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.2, 1)) (g := fun r : ℕ × ℕ => r.1 - r.2)
      (PolyRaw.pair hz (PolyRaw.const 1)) BinaryNatArith.natSub_raw
  have hf : PolyRaw (fun q : (ℕ × List ℕ) × ℕ =>
      if decide (q.2 = q.1.1) then [] else if decide (q.2 < q.1.1) then [q.2] else [q.2 - 1]) :=
    PolyRaw.ite heq PolyRaw.nil (PolyRaw.ite hlt (PolyRaw.singleton hz) (PolyRaw.singleton hpred))
  exact PolyRaw.listFlatMap (h := fun p : ℕ × List ℕ => p.2)
    (f := fun p z => if decide (z = p.1) then [] else if decide (z < p.1) then [z] else [z - 1])
    PolyRaw.snd hf

theorem polyRaw_take_one {β : Type} [MetaMathlibExt.BitstringEncoding β] :
    PolyRaw (fun l : List β => l.take 1) :=
  (PolyRaw.comp (PolyRaw.pair PolyRaw.id (PolyRaw.const 0)) PolyRaw.dropTakeOne).congr
    fun l => by simp

theorem polyRaw_eqL : PolyRaw (fun p : List ℕ × List ℕ => eqL p.1 p.2) := by
  have hl : PolyRaw (fun p : List ℕ × List ℕ => decide (p.1.length = p.2.length)) :=
    PolyRaw.comp (f := fun p : List ℕ × List ℕ => (p.1.length, p.2.length))
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.length)
        (PolyRaw.comp PolyRaw.snd PolyRaw.length)) PolyRaw.natEq
  have hf : PolyRaw (fun q : (List ℕ × List ℕ) × (ℕ × ℕ) =>
      if decide (q.2.1 = q.2.2) then ([] : List Bool) else [true]) :=
    PolyRaw.ite (PolyRaw.comp PolyRaw.snd PolyRaw.natEq) PolyRaw.nil
      (PolyRaw.singleton (PolyRaw.const true))
  have hz : PolyRaw (fun p : List ℕ × List ℕ =>
      ((p.1.zip p.2).flatMap fun r => if decide (r.1 = r.2) then [] else [true])) :=
    PolyRaw.listFlatMap (h := fun p : List ℕ × List ℕ => p.1.zip p.2)
      (f := fun _ r => if decide (r.1 = r.2) then [] else [true]) PolyRaw.zip hf
  have hz0 : PolyRaw (fun p : List ℕ × List ℕ =>
      decide (((p.1.zip p.2).flatMap fun r => if decide (r.1 = r.2) then [] else [true]).length
        = 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hz PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq
  exact PolyRaw.boolOp (· && ·) hl hz0

theorem polyRaw_memL : PolyRaw (fun p : List ℕ × List (List ℕ) => memL p.1 p.2) := by
  have hf : PolyRaw (fun q : (List ℕ × List (List ℕ)) × List ℕ =>
      if eqL q.1.1 q.2 then [true] else ([] : List Bool)) :=
    PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
      polyRaw_eqL) (PolyRaw.singleton (PolyRaw.const true)) PolyRaw.nil
  have hm : PolyRaw (fun p : List ℕ × List (List ℕ) =>
      (p.2.flatMap fun S' => if eqL p.1 S' then [true] else ([] : List Bool))) :=
    PolyRaw.listFlatMap (h := fun p : List ℕ × List (List ℕ) => p.2)
      (f := fun p S' => if eqL p.1 S' then [true] else []) PolyRaw.snd hf
  exact PolyRaw.comp (f := fun p : List ℕ × List (List ℕ) =>
      (0, (p.2.flatMap fun S' => if eqL p.1 S' then [true] else ([] : List Bool)).length))
    (g := fun r : ℕ × ℕ => decide (r.1 < r.2))
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp hm PolyRaw.length)) PolyRaw.natLt

theorem polyRaw_delSplits :
    PolyRaw (fun p : ℕ × ℕ × List (List ℕ) => delSplits p.1 p.2.1 p.2.2) := by
  have hd : PolyRaw (fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ => delList q.1.2.1 q.2) :=
    PolyRaw.comp (f := fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ => (q.1.2.1, q.2))
      (PolyRaw.pair (PolyRaw.comp (f := fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ => q.1)
          PolyRaw.fst (PolyRaw.comp (f := fun r : ℕ × ℕ × List (List ℕ) => r.2) PolyRaw.snd
            PolyRaw.fst))
        PolyRaw.snd) polyRaw_delList
  have hlen := PolyRaw.comp hd PolyRaw.length
  have hm1 : PolyRaw (fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ => q.1.1 - 1) :=
    PolyRaw.comp (f := fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ => (q.1.1, 1))
      (g := fun r : ℕ × ℕ => r.1 - r.2)
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) (PolyRaw.const 1))
      BinaryNatArith.natSub_raw
  have hc : PolyRaw (fun q : (ℕ × ℕ × List (List ℕ)) × List ℕ =>
      decide ((delList q.1.2.1 q.2).length = 0) ||
        decide ((delList q.1.2.1 q.2).length = q.1.1 - 1)) :=
    PolyRaw.boolOp (· || ·) (PolyRaw.comp (PolyRaw.pair hlen (PolyRaw.const 0)) PolyRaw.natEq)
      (PolyRaw.comp (PolyRaw.pair hlen hm1) PolyRaw.natEq)
  exact PolyRaw.listFlatMap (h := fun p : ℕ × ℕ × List (List ℕ) => p.2.2)
    (f := fun p S => if decide ((delList p.2.1 S).length = 0) ||
      decide ((delList p.2.1 S).length = p.1 - 1) then [] else [delList p.2.1 S])
    (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.ite hc PolyRaw.nil (PolyRaw.singleton hd))

theorem polyRaw_cherryXs : PolyRaw (fun p : List (List ℕ) × List (List ℕ) => cherryXs p.1 p.2) := by
  have hc : PolyRaw (fun q : (List (List ℕ) × List (List ℕ)) × List ℕ =>
      decide (q.2.length = 2) && memL q.2 q.1.2) :=
    PolyRaw.boolOp (· && ·)
      (PolyRaw.comp (f := fun q : (List (List ℕ) × List (List ℕ)) × List ℕ => (q.2.length, 2))
        (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
        (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length) (PolyRaw.const 2))
        PolyRaw.natEq)
      (PolyRaw.comp (f := fun q : (List (List ℕ) × List (List ℕ)) × List ℕ => (q.2, q.1.2))
        (g := fun r : List ℕ × List (List ℕ) => memL r.1 r.2)
        (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) polyRaw_memL)
  have hS : PolyRaw (fun p : List (List ℕ) × List (List ℕ) =>
      (p.1.flatMap fun S => if decide (S.length = 2) && memL S p.2 then [S] else [])) :=
    PolyRaw.listFlatMap (h := fun p : List (List ℕ) × List (List ℕ) => p.1)
      (f := fun p S => if decide (S.length = 2) && memL S p.2 then [S] else []) PolyRaw.fst
      (PolyRaw.ite hc (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  exact PolyRaw.listFlatMap (f := fun _ S => S.take 1) (PolyRaw.comp hS polyRaw_take_one)
    (PolyRaw.comp PolyRaw.snd polyRaw_take_one)

/- Split instances: taxa count, the splits of both trees, the parameter. -/
abbrev SI := ℕ × List (List ℕ) × List (List ℕ) × ℕ

theorem polyRaw_s21 : PolyRaw (fun s : SI => s.2.1) :=
  PolyRaw.comp (f := fun s : SI => s.2) (g := fun r : List (List ℕ) × List (List ℕ) × ℕ => r.1)
    PolyRaw.snd PolyRaw.fst

theorem polyRaw_s221 : PolyRaw (fun s : SI => s.2.2.1) :=
  PolyRaw.comp (f := fun s : SI => s.2) (g := fun r : List (List ℕ) × List (List ℕ) × ℕ => r.2.1)
    PolyRaw.snd (PolyRaw.comp (f := fun r : List (List ℕ) × List (List ℕ) × ℕ => r.2)
      (g := fun r : List (List ℕ) × ℕ => r.1) PolyRaw.snd PolyRaw.fst)

theorem polyRaw_s222 : PolyRaw (fun s : SI => s.2.2.2) :=
  PolyRaw.comp (f := fun s : SI => s.2) (g := fun r : List (List ℕ) × List (List ℕ) × ℕ => r.2.2)
    PolyRaw.snd (PolyRaw.comp (f := fun r : List (List ℕ) × List (List ℕ) × ℕ => r.2)
      (g := fun r : List (List ℕ) × ℕ => r.2) PolyRaw.snd PolyRaw.snd)

theorem polyRaw_cherryXs_s : PolyRaw (fun s : SI => cherryXs s.2.1 s.2.2.1) :=
  PolyRaw.comp (f := fun s : SI => (s.2.1, s.2.2.1))
    (g := fun r : List (List ℕ) × List (List ℕ) => cherryXs r.1 r.2)
    (PolyRaw.pair polyRaw_s21 polyRaw_s221) polyRaw_cherryXs

theorem polyRaw_delAll {j : SI → List (List ℕ)} (hj : PolyRaw j) :
    PolyRaw (fun s : SI => (cherryXs s.2.1 s.2.2.1).flatMap fun x => delSplits s.1 x (j s)) := by
  have hq : PolyRaw (fun q : SI × ℕ => (q.1.1, q.2, j q.1)) :=
    PolyRaw.pair (PolyRaw.comp (f := fun q : SI × ℕ => q.1) (g := fun s : SI => s.1)
        PolyRaw.fst PolyRaw.fst)
      (PolyRaw.pair PolyRaw.snd (PolyRaw.comp (f := fun q : SI × ℕ => q.1) PolyRaw.fst hj))
  exact PolyRaw.listFlatMap (h := fun s : SI => cherryXs s.2.1 s.2.2.1)
    (f := fun s x => delSplits s.1 x (j s)) polyRaw_cherryXs_s
    (PolyRaw.comp (f := fun q : SI × ℕ => (q.1.1, q.2, j q.1))
      (g := fun r : ℕ × ℕ × List (List ℕ) => delSplits r.1 r.2.1 r.2.2) hq polyRaw_delSplits)

theorem polyRaw_cherryStep : PolyRaw cherryStep := by
  have hm1 : PolyRaw (fun s : SI => s.1 - 1) :=
    PolyRaw.comp (f := fun s : SI => (s.1, 1)) (g := fun r : ℕ × ℕ => r.1 - r.2)
      (PolyRaw.pair PolyRaw.fst (PolyRaw.const 1)) BinaryNatArith.natSub_raw
  have hc : PolyRaw (fun s : SI => decide ((cherryXs s.2.1 s.2.2.1).length = 0)) :=
    PolyRaw.comp (f := fun s : SI => ((cherryXs s.2.1 s.2.2.1).length, 0))
      (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
      (PolyRaw.pair (PolyRaw.comp polyRaw_cherryXs_s PolyRaw.length) (PolyRaw.const 0))
      PolyRaw.natEq
  have hout : PolyRaw (fun s : SI => (s.1 - 1,
      (cherryXs s.2.1 s.2.2.1).flatMap fun x => delSplits s.1 x s.2.1,
      (cherryXs s.2.1 s.2.2.1).flatMap fun x => delSplits s.1 x s.2.2.1, s.2.2.2)) :=
    PolyRaw.pair hm1 (PolyRaw.pair (polyRaw_delAll polyRaw_s21)
      (PolyRaw.pair (polyRaw_delAll polyRaw_s221) polyRaw_s222))
  exact (PolyRaw.ite hc (PolyRaw.pair (PolyRaw.const false) PolyRaw.id)
    (PolyRaw.pair (PolyRaw.const true) hout)).congr fun s => rfl

/-! ### Their sizes -/

theorem len_delList_le (x : ℕ) (S : List ℕ) :
    (bitEncode (delList x S)).length ≤ (bitEncode S).length := by
  induction S with
  | nil => simp [delList]
  | cons z S ih =>
    have e : delList x (z :: S) =
        (if decide (z = x) then [] else if decide (z < x) then [z] else [z - 1]) ++
          delList x S := by
      simp [delList]
    rw [e, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
      length_delimit]
    have hz : (bitEncode (if decide (z = x) then [] else if decide (z < x) then [z] else
        [z - 1])).length ≤ 2 * (bitEncode z).length + 1 := by
      split_ifs
      · simp [PolyRaw.encode_nil]
      · simp [PolyRaw.encode_cons, PolyRaw.encode_nil, length_delimit]
      · simp only [PolyRaw.encode_cons, PolyRaw.encode_nil, List.append_nil, length_delimit,
          MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        have := Nat.size_le_size (Nat.sub_le z 1)
        omega
    omega

theorem len_delSplits_le (m x : ℕ) (l : List (List ℕ)) :
    (bitEncode (delSplits m x l)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp [delSplits]
  | cons S l ih =>
    have e : delSplits m x (S :: l) =
        (if decide ((delList x S).length = 0) || decide ((delList x S).length = m - 1) then []
          else [delList x S]) ++ delSplits m x l := by
      simp [delSplits]
    rw [e, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
      length_delimit]
    have hS := len_delList_le x S
    have h : (bitEncode (if decide ((delList x S).length = 0) ||
        decide ((delList x S).length = m - 1) then [] else [delList x S])).length ≤
        2 * (bitEncode S).length + 1 := by
      split_ifs
      · simp [PolyRaw.encode_nil]
      · simp only [PolyRaw.encode_cons, PolyRaw.encode_nil, List.append_nil, length_delimit]
        omega
    omega

theorem length_cherryXs_le (l l' : List (List ℕ)) : (cherryXs l l').length ≤ 1 := by
  unfold cherryXs
  generalize (l.flatMap fun S => if decide (S.length = 2) && memL S l' then [S] else []) = L
  cases L with
  | nil => simp
  | cons S L => simp [List.length_take]

theorem len_flatMap_le_of_length_le_one {xs : List ℕ} (h : xs.length ≤ 1)
    (g : ℕ → List (List ℕ)) (c : ℕ) (hg : ∀ x ∈ xs, (bitEncode (g x)).length ≤ c) :
    (bitEncode (xs.flatMap g)).length ≤ c := by
  match xs, h with
  | [], _ => simp [PolyRaw.encode_nil]
  | [x], _ => simpa using hg x (List.mem_singleton_self x)

theorem len_cherryStep_le (s : SI) :
    (bitEncode (cherryStep s).2).length ≤ (bitEncode s).length := by
  obtain ⟨m, l, l', k⟩ := s
  unfold cherryStep
  split_ifs
  · exact le_rfl
  · simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have h1 := len_flatMap_le_of_length_le_one (length_cherryXs_le l l')
      (fun x => delSplits m x l) _ (fun x _ => len_delSplits_le m x l)
    have h2 := len_flatMap_le_of_length_le_one (length_cherryXs_le l l')
      (fun x => delSplits m x l') _ (fun x _ => len_delSplits_le m x l')
    have h3 := Nat.size_le_size (Nat.sub_le m 1)
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
