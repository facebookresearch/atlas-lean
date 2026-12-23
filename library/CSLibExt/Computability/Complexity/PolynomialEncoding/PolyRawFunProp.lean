/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Data.List.Dedup
public import Mathlib.Tactic.FunProp
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Raw polynomial-time maps with `fun_prop`

This module registers raw polynomial-time maps
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`) as a function property of the tactic `fun_prop`,
together with the closure properties of `PolyRaw` in composed form: for a map $F$ and raw
polynomial-time maps $f, g, \dots$, the map $a \mapsto F(f(a), g(a), \dots)$ is raw
polynomial-time. With them `fun_prop` proves that a list program with a shared context is raw
polynomial-time.

The operations are the components of a pair, comparisons, Boolean combinations and case
distinctions, and on lists the length, concatenation, positions, filters, bounded quantifiers,
membership, prefixes and suffixes, entries, the position of an element and the removal of
duplicates. A loop over a fixed list needs no uniformity in the index: `PolyRaw.flatMap_const` and
`PolyRaw.map_const`.

Source: derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.PolynomialEncoding.PolyRaw

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

attribute [fun_prop] PolyRaw PolyRaw.id const comp pair cons append natAdd natMul natDiv natSub
  listFlatMapIdx listFlatMap listMap listMapIdx

-- Every polynomial-time computable map from pairs of bit strings to a type with a canonical
-- bitstring encoding is raw polynomial-time.
theorem of_bitsPair {g : List Bool × List Bool → β} (hg : IsPolyTime g) : PolyRaw g :=
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  of_decoder (polyPair (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
    (fun p => by simp [encode_prod, unframeBits_encode]) hg

/-! ### Pairs, comparisons and case distinctions -/

-- If `f` is raw polynomial-time, then so is the map sending `a` to the first component of `f a`.
@[fun_prop]
theorem fst_comp {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun a => (f a).1) := comp hf fst

-- If `f` is raw polynomial-time, then so is the map sending `a` to the second component of `f a`.
@[fun_prop]
theorem snd_comp {f : α → β × γ} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2) := comp hf snd

-- If `f` and `g` are raw polynomial-time maps to the natural numbers, then so is the test
-- `f a < g a`.
@[fun_prop]
theorem decide_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := comp (pair hf hg) natLt

-- If `f` and `g` are raw polynomial-time, then so is the test `f a = g a`.
@[fun_prop]
theorem decide_eq {f g : α → β} [∀ a, Decidable (f a = g a)] (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => [decide (F x = G x)], polyBit ((polyPair hF hG).comp polyListEq), fun a => ?_⟩
  have h : bitEncode (f a) = bitEncode (g a) ↔ f a = g a :=
    ⟨fun h => by simpa using congrArg (bitDecode (α := β)) h, congrArg _⟩
  simp [hFe, hGe, encode_bool, h]

-- The negation of a raw polynomial-time test is raw polynomial-time.
@[fun_prop]
theorem not_comp {p : α → Bool} (hp : PolyRaw p) : PolyRaw (fun a => !p a) :=
  boolOp (fun b _ => !b) hp hp

-- The conjunction of two raw polynomial-time tests is raw polynomial-time.
@[fun_prop]
theorem and_comp {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a && q a) := boolOp Bool.and hp hq

-- The disjunction of two raw polynomial-time tests is raw polynomial-time.
@[fun_prop]
theorem or_comp {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a || q a) := boolOp Bool.or hp hq

-- If the tests of two decidable conditions `p a` and `q a` are raw polynomial-time, then so is the
-- test of `p a ∧ q a`.
@[fun_prop]
theorem decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∧ q a)) :=
  (boolOp Bool.and hp hq).congr fun a => by simp

-- If the test of a decidable condition `p a` and the maps `f` and `g` are raw polynomial-time, then
-- so is the map sending `a` to `f a` when `p a` holds and to `g a` otherwise.
@[fun_prop]
theorem ite_comp {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) :=
  (ite hp hf hg).congr fun a => by simp

/-! ### Lists -/

-- If `l` is a raw polynomial-time map to lists, then so is the map sending `a` to the length of
-- `l a`.
@[fun_prop]
theorem length_comp {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).length) :=
  comp hl length

-- If `l` is a raw polynomial-time map to lists, then so is the map sending `a` to the list of the
-- numbers below the length of `l a`.
@[fun_prop]
theorem range_length_comp {l : α → List δ} (hl : PolyRaw l) :
    PolyRaw (fun a => List.range (l a).length) :=
  comp (g := fun l : List δ => List.range l.length) hl rangeLength

-- If `L` is a raw polynomial-time map to lists of lists, then so is the map sending `a` to the
-- concatenation of the lists in `L a`.
@[fun_prop]
theorem flatten_comp {L : α → List (List δ)} (hL : PolyRaw L) :
    PolyRaw (fun a => (L a).flatten) := comp hL flatten

-- If `l` is a raw polynomial-time map to lists, then so is the map sending `a` to the list of the
-- elements of `l a`, each paired with its position.
@[fun_prop]
theorem zipIdx_comp {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).zipIdx) :=
  comp (g := fun l : List δ => l.zipIdx) hl zipIdx

-- If `l` is a raw polynomial-time map to lists, then so is the test that `l a` is empty.
@[fun_prop]
theorem isEmpty_comp {l : α → List δ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).isEmpty) := by
  obtain ⟨L, hL, hLe⟩ := hl
  refine ⟨fun x => [(L x).isEmpty], polyBit (hL.comp polyIsEmpty), fun a => ?_⟩
  cases h : l a with
  | nil => simp [hLe, h, encode_nil, encode_bool]
  | cons d t => cases hd : bitEncode d <;> simp [hLe, h, encode_cons, encode_bool, delimit, hd]

-- If `l` is a raw polynomial-time map to lists and `d` is fixed, then so is the map sending `a` to
-- the first element of `l a`, or to `d` when `l a` is empty.
@[fun_prop]
theorem headD_comp {l : α → List δ} (hl : PolyRaw l) (d : δ) :
    PolyRaw (fun a => (l a).headD d) := by
  obtain ⟨L, hL, hLe⟩ := hl
  refine ⟨fun x => if (L x).isEmpty then bitEncode d else firstFrame (L x),
    polyIte (hL.comp polyIsEmpty) (polyConst _) (hL.comp polyFirstFrame), fun a => ?_⟩
  cases h : l a with
  | nil => simp [hLe, h, encode_nil]
  | cons e t =>
    have : (delimit (bitEncode e) ++ bitEncode t).isEmpty = false := by
      cases bitEncode e <;> simp [delimit]
    simp [hLe, h, encode_cons, this]

-- If `l` is a raw polynomial-time map to lists and `(a, d) ↦ p a d` is a raw polynomial-time test,
-- then so is the map sending `a` to the list of the elements `d` of `l a` with `p a d`.
@[fun_prop]
theorem filter_comp {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (l a).filter (p a)) := by
  refine (listFlatMap (f := fun a d => if p a d then [d] else []) hl
    (ite hp (singleton snd) nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih => cases hd : p a d <;> simp [hd, ih]

-- If `l` is a raw polynomial-time map to lists and `(a, d) ↦ p a d` is a raw polynomial-time test,
-- then so is the test that some element `d` of `l a` satisfies `p a d`.
@[fun_prop]
theorem any_comp {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (l a).any (p a)) :=
  (not_comp (isEmpty_comp (filter_comp hl hp))).congr fun a => by
    rw [Bool.eq_iff_iff]
    simp

-- If `l` is a raw polynomial-time map to lists and `(a, d) ↦ p a d` is a raw polynomial-time test,
-- then so is the test that every element `d` of `l a` satisfies `p a d`.
@[fun_prop]
theorem all_comp {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (l a).all (p a)) :=
  (not_comp (any_comp (p := fun a d => !p a d) hl (not_comp hp))).congr fun a => by
    rw [List.all_eq_not_any_not]

-- If `f` and a map `l` to lists are raw polynomial-time, then so is the test `f a ∈ l a`.
@[fun_prop]
theorem decide_mem {f : α → δ} {l : α → List δ} [∀ a, Decidable (f a ∈ l a)] (hf : PolyRaw f)
    (hl : PolyRaw l) : PolyRaw (fun a => decide (f a ∈ l a)) := by
  classical
  refine (any_comp (p := fun a d => decide (d = f a)) hl
    (decide_eq snd (comp fst hf))).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

omit [BitstringEncoding δ] in
private theorem flatMap_zipIdx_ite_lt (l : List δ) (n : ℕ) : ∀ k : ℕ,
    ((l.zipIdx k).flatMap fun di => if di.2 < n then [di.1] else []) = l.take (n - k) ∧
      ((l.zipIdx k).flatMap fun di => if di.2 < n then [] else [di.1]) = l.drop (n - k) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    intro k
    simp only [List.zipIdx_cons, List.flatMap_cons, ih]
    by_cases h : k < n
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      simp [h, hm, show n - (k + 1) = m by omega]
    · simp [h, show n - k = 0 by omega, show n - (k + 1) = 0 by omega]

-- If a map `l` to lists and a map `n` to natural numbers are raw polynomial-time, then so is the
-- map sending `a` to the first `n a` elements of `l a`.
@[fun_prop]
theorem take_comp {l : α → List δ} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) :
    PolyRaw (fun a => (l a).take (n a)) :=
  (listFlatMapIdx (f := fun a di => if di.2 < n a then [di.1] else []) hl
    (by fun_prop)).congr fun a => (flatMap_zipIdx_ite_lt (l a) (n a) 0).1

-- If a map `l` to lists and a map `n` to natural numbers are raw polynomial-time, then so is the
-- map sending `a` to `l a` without its first `n a` elements.
@[fun_prop]
theorem drop_comp {l : α → List δ} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) :
    PolyRaw (fun a => (l a).drop (n a)) :=
  (listFlatMapIdx (f := fun a di => if di.2 < n a then [] else [di.1]) hl
    (by fun_prop)).congr fun a => (flatMap_zipIdx_ite_lt (l a) (n a) 0).2

-- If a map `l` to lists and a map `n` to natural numbers are raw polynomial-time and `d` is fixed,
-- then so is the map sending `a` to the entry of `l a` at position `n a`, or to `d` when there is
-- none.
@[fun_prop]
theorem getD_comp {l : α → List δ} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) (d : δ) :
    PolyRaw (fun a => (l a).getD (n a) d) :=
  (headD_comp (drop_comp hl hn) d).congr fun a => by
    simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]

-- If a map `l` to lists and a map `f` are raw polynomial-time, then so is the map sending `a` to
-- the first position of `f a` in `l a`, or to the length of `l a` when `f a` does not occur.
@[fun_prop]
theorem idxOf_comp [BEq δ] [LawfulBEq δ] {f : α → δ} {l : α → List δ} (hf : PolyRaw f)
    (hl : PolyRaw l) : PolyRaw (fun a => (l a).idxOf (f a)) := by
  classical
  refine (headD_comp (append (listFlatMapIdx (f := fun a di => if di.1 = f a then [di.2] else [])
    hl (by fun_prop)) (singleton (length_comp hl))) 0).congr fun a => ?_
  suffices h : ∀ (l : List δ) (k m : ℕ), ((((l.zipIdx k).flatMap fun di =>
      if di.1 = f a then [di.2] else []) ++ [m]).headD 0) =
        if f a ∈ l then k + l.idxOf (f a) else m by
    rw [h, Nat.zero_add]
    split_ifs with hm
    · rfl
    · exact (List.idxOf_eq_length hm).symm
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    intro k m
    rw [List.zipIdx_cons, List.flatMap_cons, List.append_assoc]
    by_cases hd : d = f a
    · simp [hd]
    · have := ih (k + 1) m
      simp only [hd, ↓reduceIte, List.nil_append, List.mem_cons, Ne.symm hd, false_or,
        List.idxOf_cons_ne _ hd] at this ⊢
      rw [this]
      split_ifs <;> omega

-- If `l` is a raw polynomial-time map to lists, then so is the map sending `a` to `l a` with only
-- the last occurrence of each element kept.
@[fun_prop]
theorem dedup_comp [DecidableEq δ] {l : α → List δ} (hl : PolyRaw l) :
    PolyRaw (fun a => (l a).dedup) := by
  refine (listFlatMapIdx (f := fun a di =>
    if di.1 ∈ (l a).drop (di.2 + 1) then [] else [di.1]) hl (by fun_prop)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, Nat.zero_add, List.zipIdx_succ, List.flatMap_map]
    simp only [List.drop_succ_cons, List.drop_zero] at ih ⊢
    rw [ih]
    by_cases hd : d ∈ l <;> simp [hd, List.dedup_cons_of_mem, List.dedup_cons_of_notMem]

/-! ### Loops over a fixed list -/

-- Let `L` be a fixed list. If `f i` is a raw polynomial-time map to lists for every `i` in `L`,
-- then so is the map sending `a` to the concatenation of the lists `f i a` for `i` in `L`, in
-- order.
theorem flatMap_const {ι : Type} (L : List ι) {f : ι → α → List β}
    (hf : ∀ i ∈ L, PolyRaw (f i)) : PolyRaw (fun a => L.flatMap fun i => f i a) := by
  induction L with
  | nil => exact nil
  | cons i L ih => exact append (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

-- Let `L` be a fixed list. If `f i` is raw polynomial-time for every `i` in `L`, then so is the map
-- sending `a` to the list of the values `f i a` for `i` in `L`, in order.
theorem map_const {ι : Type} (L : List ι) {f : ι → α → β} (hf : ∀ i ∈ L, PolyRaw (f i)) :
    PolyRaw (fun a => L.map fun i => f i a) :=
  (flatMap_const L (f := fun i a => [f i a]) fun i hi => singleton (hf i hi)).congr fun _ =>
    List.map_eq_flatMap.symm

end Cslib.Complexity.PolynomialEncoding.PolyRaw
