/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from the following files in
yooeonwoo/erdos-118-larson-lean, revision b38c9138da37277e250485c8ad1f68ae9124428b:

`Erdos118Larson/{Base,BlueAdv,BlueB1,BlueB2,BlueB3,BlueB4,BlueBase,BlueFinal}.lean`
`Erdos118Larson/{BlueIn1,BlueInB,BlueLoop,BlueOut,BlueRoot,BlueSolo,Canon,Dich}.lean`
`Erdos118Larson/{Game,Moves,RedAssemble,RedCell,RedCode,RedFinal,RedMain}.lean`
`Erdos118Larson/{RedMerge,RedOrder,RedPath}.lean`

Copyright 2026 Eonwoo Yoo.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Author: Eonwoo Yoo.
-/

module

public import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Sigma
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# The ordinal refutation of Erdős Problem 118

The ordinal `ω ^ (ω ^ (2 : Ordinal))` satisfies the triangle partition relation and fails
the partition relation at five. We represent this ordinal by finite words of finite words.
A game on pairs of words establishes the triangle relation. A coloring defined by interleaving
marked coordinates has neither a red copy of the full order type nor a blue five-clique.

## Attribution

Source: T. F. Bloom, Erdős Problems, Problem #118, https://www.erdosproblems.com/118 (status
DISPROVED). UnsolvedMath record UM-30006730 (`EP-118`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

section

namespace OrdinalPartition

open Ordinal
open scoped Ordinal

/-- An ordered tuple has a most significant coordinate, followed by a shorter tuple. -/
def Tuple (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => A ×ₗ Tuple A n

instance tupleOrder (A : Type) [LinearOrder A] (n : ℕ) : LinearOrder (Tuple A n) := by
  induction n with
  | zero => exact inferInstanceAs (LinearOrder Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (LinearOrder (A ×ₗ Tuple A n))

instance tupleWF (A : Type) [LinearOrder A] [WellFoundedLT A] (n : ℕ) :
    WellFoundedLT (Tuple A n) := by
  induction n with
  | zero => exact inferInstanceAs (WellFoundedLT Unit)
  | succ n ih =>
    let instLocalAuto1 := ih
    exact inferInstanceAs (WellFoundedLT (A ×ₗ Tuple A n))

theorem type_tuple (A : Type) [LinearOrder A] [WellFoundedLT A] (n : ℕ) :
    typeLT (Tuple A n) = (typeLT A) ^ n := by
  induction n with
  | zero => exact (type_eq_one_of_unique (α := Unit) (· < ·)).trans (pow_zero _).symm
  | succ n ih =>
    change type (Prod.Lex (· < · : A → A → Prop)
      (· < · : Tuple A n → Tuple A n → Prop)) = _
    rw [type_prod_lex, pow_succ]
    exact congrArg (· * (typeLT A)) ih

/-- Finite words, ordered by length and lexicographically within a length. -/
abbrev Words (A : Type) := Σₗ n, Tuple A n

/-- Embed the block of length n above the cut a^n, where a is the alphabet's order type. -/
private noncomputable def wordCode {A : Type} [LinearOrder A] [WellFoundedLT A]
    (w : Words A) : Ordinal.{0} :=
  (typeLT A) ^ w.1 + typein (α := Tuple A w.1) (· < ·) w.2

private theorem wordCode_lt {A : Type} [LinearOrder A] [WellFoundedLT A]
    (h : 1 < typeLT A) (w : Words A) {m : ℕ} (hm : w.1 < m) :
    wordCode w < (typeLT A) ^ m := by
  have ht := (typein_lt_type (α := Tuple A w.1) (· < ·) w.2).trans_eq (type_tuple A w.1)
  simpa only [wordCode, opow_natCast, mul_one] using
    (opow_mul_add_lt_opow (u := (w.1 : Ordinal)) (x := (m : Ordinal)) h
      (by simpa only [opow_natCast] using ht) (by exact_mod_cast hm))

private theorem wordCode_strictMono {A : Type} [LinearOrder A] [WellFoundedLT A]
    (h : 1 < typeLT A) : StrictMono (wordCode (A := A)) := by
  intro x y hxy
  rcases Sigma.Lex.lt_def.mp hxy with hlen | ⟨heq, htail⟩
  · exact (wordCode_lt h x hlen).trans_le le_self_add
  · obtain ⟨n, v⟩ := x
    obtain ⟨m, w⟩ := y
    change n = m at heq
    subst m
    exact add_lt_add_right ((typein_lt_typein _).2 htail) _

instance wordsWF (A : Type) [LinearOrder A] [WellFoundedLT A] : WellFoundedLT (Words A) :=
  ⟨by
    rintro ⟨n, w⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      induction w using (wellFounded_lt (α := Tuple A n)).induction with
      | h w iw =>
        constructor
        rintro ⟨m, v⟩ h
        rcases h with ⟨_, _, hlen⟩ | ⟨_, _, ht⟩
        · exact ih _ hlen _
        · exact iw _ ht⟩

/-- Each fixed length has type a^n, and all lengths together have type a^ω. -/
theorem type_words (A : Type) [LinearOrder A] [WellFoundedLT A] (h : 1 < typeLT A) :
    typeLT (Words A) = (typeLT A) ^ ω := by
  apply le_antisymm
  · let f (w : Words A) : ((typeLT A) ^ ω).ToType :=
      ToType.mk ⟨wordCode w, (wordCode_lt h w (Nat.lt_succ_self _)).trans_le
        (by rw [← iSup_pow_natCast h.pos]; exact Ordinal.le_iSup _ (w.1 + 1))⟩
    have hmono : StrictMono f := fun x y hxy =>
      ToType.mk.strictMono (show wordCode x < wordCode y from wordCode_strictMono h hxy)
    simpa only [type_toType] using (RelEmbedding.ofMonotone f hmono).ordinal_type_le
  · rw [← iSup_pow_natCast h.pos]
    apply Ordinal.iSup_le
    intro n
    let f (w : Tuple A n) : Words A := ⟨n, w⟩
    have hf : StrictMono f := fun _ _ hlt => Sigma.Lex.right _ _ hlt
    simpa only [type_tuple] using (RelEmbedding.ofMonotone f hf).ordinal_type_le

/-- Read a tuple from its most significant coordinate to its least significant coordinate. -/
def tupleList {A : Type} : {n : ℕ} → Tuple A n → List A
  | 0, _ => []
  | _ + 1, t => (ofLex t).1 :: tupleList (ofLex t).2

/-- A word of words of natural numbers. Both levels use the length-first order. -/
abbrev Model := Words (Words ℕ)

noncomputable abbrev target : Ordinal.{0} := ω ^ ω ^ (2 : Ordinal.{0})

theorem type_model : typeLT Model = target := by
  have inner : typeLT (Words ℕ) = ω ^ (ω : Ordinal.{0}) := by
    rw [type_words, type_nat_lt]
    simpa only [type_nat_lt] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)
  have h : 1 < typeLT (Words ℕ) := by
    rw [inner]
    exact one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩
  rw [type_words _ h, inner, ← opow_mul]
  change ω ^ (ω * ω) = ω ^ ω ^ (2 : Ordinal.{0})
  congr 1
  exact (pow_two _).symm.trans (opow_natCast ω 2).symm

/-- A word is sent to its rank in the length-first order, viewed as a point of the target. -/
noncomputable def modelIso : Model ≃o target.ToType :=
  (OrderIso.ofRelIsoLT (enum (α := Model) (· < ·))).symm |>.trans
    ((Set.orderIsoOfEq _ _ (by rw [show type (α := Model) (· < ·) = target from type_model])).trans
      ToType.mk)


/-- A self-embedding selects a copy of the whole order on which the graph has no edges. -/
def IndependentCopy {A : Type*} [LinearOrder A] (G : SimpleGraph A) : Prop :=
  ∃ f : A ↪o A, ∀ x y, ¬ G.Adj (f x) (f y)

/-- The one-graph formulation of the partition relation with a finite blue target. -/
def PartitionProperty (A : Type*) [LinearOrder A] (n : ℕ) : Prop :=
  ∀ G : SimpleGraph A, G.CliqueFree n → IndependentCopy G

theorem independentCopy_iff {A : Type*} [LinearOrder A] [WellFoundedLT A] (G : SimpleGraph A) :
    IndependentCopy G ↔ ∃ s, G.IsIndepSet s ∧ typeLT s = typeLT A := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Set.range f, ?_, f.orderIso.symm.toRelIsoLT.ordinalType_congr⟩
    apply G.isIndepSet_iff.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact hf x y
  · rintro ⟨s, hs, ht⟩
    obtain ⟨iso⟩ := type_eq.mp ht
    let e : A ≃o s := OrderIso.ofRelIsoLT iso.symm
    refine ⟨e.toOrderEmbedding.trans (OrderEmbedding.subtype _), ?_⟩
    intro x y
    by_cases h : (e x).val = (e y).val
    · change ¬ G.Adj (e x).val (e y).val
      rw [h]
      exact G.loopless.irrefl _
    · exact (G.isIndepSet_iff.mp hs) (e x).2 (e y).2 h

private theorem partitionProperty_map {A B : Type*} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) {n : ℕ} (h : PartitionProperty A n) : PartitionProperty B n := by
  intro G hG
  let H := G.comap e
  have hH : H.CliqueFree n := hG.comap (SimpleGraph.Iso.comap e.toEquiv G).isContained
  obtain ⟨f, hf⟩ := h H hH
  exact ⟨(e.symm.toOrderEmbedding.trans f).trans e.toOrderEmbedding,
    fun x y => hf (e.symm x) (e.symm y)⟩

theorem partitionProperty_congr {A B : Type*} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) (n : ℕ) : PartitionProperty A n ↔ PartitionProperty B n :=
  ⟨partitionProperty_map e, partitionProperty_map e.symm⟩


/- ## Finite colorings of the model -/

/-- Every finite coloring of the vertices contains a monochromatic copy of the whole order. -/
def VertexIndivisible (A : Type) [LinearOrder A] : Prop :=
  ∀ {C : Type} [Finite C] (color : A → C), ∃ e : A ↪o A, ∃ c : C, ∀ a, color (e a) = c

theorem vertexIndivisible_nat : VertexIndivisible ℕ := by
  intro C _ color
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  let e := Nat.Subtype.orderIsoOfNat (color ⁻¹' {c})
  exact ⟨e.toOrderEmbedding.trans (OrderEmbedding.subtype _), c, fun n => (e n).2⟩

theorem vertexIndivisible_unit : VertexIndivisible Unit := by
  intro C _ color
  exact ⟨(OrderIso.refl _).toOrderEmbedding, color (), fun _ => rfl⟩

theorem VertexIndivisible.prod {A B : Type} [LinearOrder A] [LinearOrder B]
    (hA : VertexIndivisible A) (hB : VertexIndivisible B) :
    VertexIndivisible (A ×ₗ B) := by
  classical
  intro C _ color
  choose f c hf using fun a : A => hB (fun b : B => color (toLex (a, b)))
  obtain ⟨e, k, he⟩ := hA c
  let g (p : A ×ₗ B) : A ×ₗ B := toLex (e (ofLex p).1, f (e (ofLex p).1) (ofLex p).2)
  have hg : StrictMono g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨h, hb⟩
    · exact Prod.Lex.left _ _ (e.strictMono h)
    · change a = a' at h
      subst a'
      exact Prod.Lex.right _ ((f (e a)).strictMono hb)
  exact ⟨OrderEmbedding.ofStrictMono g hg, k, fun ⟨a, b⟩ => (hf (e a) b).trans (he a)⟩

theorem VertexIndivisible.tuple {A : Type} [LinearOrder A] (hA : VertexIndivisible A)
    (n : ℕ) : VertexIndivisible (Tuple A n) := by
  induction n with
  | zero => exact vertexIndivisible_unit
  | succ n ih => exact hA.prod ih

/-- Embed every length in a later length using an embedding of the corresponding tuples. -/
private def liftWordBlocks {A : Type} [LinearOrder A] (k : ℕ → ℕ) (hk : StrictMono k)
    (f : ∀ n, Tuple A n ↪o Tuple A (k n)) : Words A ↪o Words A :=
  OrderEmbedding.ofStrictMono (fun w => ⟨k w.1, f w.1 w.2⟩) (by
    intro x y h
    obtain ⟨n, x⟩ := x
    obtain ⟨m, y⟩ := y
    rcases Sigma.Lex.lt_def.mp h with hnm | ⟨hnm, hxy⟩
    · exact Sigma.Lex.left _ _ (hk hnm)
    · change n = m at hnm
      subst m
      exact Sigma.Lex.right _ _ ((f n).strictMono hxy))

private noncomputable def embedOfTypeLE {A B : Type} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] (h : typeLT A ≤ typeLT B) : A ↪o B :=
  (Ordinal.type_le_iff'.mp h).some.orderEmbeddingOfLTEmbedding

/-- Finite-color vertex indivisibility persists under length-first finite words. The infinite
pigeonhole principle selects one color on unboundedly many lengths. -/
theorem VertexIndivisible.words {A : Type} [LinearOrder A] [WellFoundedLT A]
    (hA : VertexIndivisible A) (ha : 1 ≤ typeLT A) : VertexIndivisible (Words A) := by
  classical
  intro C _ color
  choose f c hf using fun n : ℕ => hA.tuple n (fun x => color ⟨n, x⟩)
  obtain ⟨k, d, hk⟩ := vertexIndivisible_nat c
  have hle (n : ℕ) : typeLT (Tuple A n) ≤ typeLT (Tuple A (k n)) := by
    simpa only [type_tuple, id_eq] using pow_le_pow_right' ha (k.strictMono.id_le n)
  let g (n : ℕ) := (embedOfTypeLE (hle n)).trans (f (k n))
  exact ⟨liftWordBlocks k k.strictMono g, d,
    fun ⟨n, x⟩ => (hf (k n) (embedOfTypeLE (hle n) x)).trans (hk n)⟩

instance tupleCountable (A : Type) [Countable A] (n : ℕ) : Countable (Tuple A n) := by
  induction n with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ n ih => exact inferInstanceAs (Countable (A × Tuple A n))

instance tupleNonempty (A : Type) [Nonempty A] (n : ℕ) : Nonempty (Tuple A n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih => exact ⟨toLex (Classical.arbitrary A, ih.some)⟩

private theorem innerWordsIndivisible : VertexIndivisible (Words ℕ) :=
  vertexIndivisible_nat.words (by rw [type_nat_lt]; exact one_lt_omega0.le)

private theorem innerWordsType_gt_one : 1 < typeLT (Words ℕ) := by
  rw [type_words, type_nat_lt]
  · exact one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩
  · simpa only [type_nat_lt] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)

/-- Every finite vertex coloring of the target model contains a full monochromatic copy. -/
theorem model_vertexIndivisible : VertexIndivisible Model :=
  innerWordsIndivisible.words innerWordsType_gt_one.le

/- ## The negative relation -/

/-- Marked runs of the pattern, indexed starting at zero. -/
def markedRun (i : Fin 11) : Bool := [0, 1, 4, 6, 9, 10].contains i.val

/-- A cut is the last allowed coordinate of the interval on its left. -/
def inRun (cut : Fin 10 → ℕ) (i : Fin 11) (z : ℕ) : Prop :=
  (∀ j : Fin 10, j.val + 1 = i.val → cut j < z) ∧
  (∀ j : Fin 10, j.val = i.val → z ≤ cut j)

/-- The two vertices occupy alternate runs, and precisely the specified runs contain a mark. -/
def MarkedPattern (X A Y B : Set ℕ) : Prop :=
  ∃ cut : Fin 10 → ℕ,
    (∀ i : Fin 11, ∃ z, inRun cut i z ∧
      (if i.val % 2 = 0 then z ∈ X else z ∈ Y) ∧
      (markedRun i = true → if i.val % 2 = 0 then z ∈ A else z ∈ B)) ∧
    (∀ z ∈ X, ∃ i : Fin 11, i.val % 2 = 0 ∧ inRun cut i z ∧ (z ∈ A → markedRun i = true)) ∧
    (∀ z ∈ Y, ∃ i : Fin 11, i.val % 2 = 1 ∧ inRun cut i z ∧ (z ∈ B → markedRun i = true))

/-- The graph of ordered occurrences of the pattern and their reversals. -/
def markedPatternGraph {V : Type*} (first : V → ℕ) (coord box : V → Set ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y =>
    first x < first y ∧ MarkedPattern (coord x) (box x) (coord y) (box y)

/-- A digit in the serialization. The Boolean records a block boundary. -/
abbrev Digit := ℕ × Bool
abbrev Digits := List Digit

def plain (xs : List ℕ) : Digits := xs.map fun a => (a, false)

def wordRaw (w : Words ℕ) : Digits := (w.1, true) :: plain (tupleList w.2)

def tupleRaw {n : ℕ} (t : Tuple (Words ℕ) n) : Digits := (tupleList t).flatMap wordRaw

def modelRaw (w : Model) : Digits :=
  (w.1, true) :: tupleRaw w.2 ++ [(0, true)]

/-- Interpret the digits as positive gaps between successive coordinates. -/
def positions (start : ℕ) : Digits → Digits
  | [] => []
  | (a, b) :: xs =>
    let j := start + a + 1
    (j, b) :: positions j xs

def modelCoords (w : Model) : Set ℕ :=
  {i | ∃ b, (i,b) ∈ positions 0 (modelRaw w)}

def modelBoxes (w : Model) : Set ℕ :=
  {i | (i,true) ∈ positions 0 (modelRaw w)}

def hasBox (xs : Digits) := xs.any Prod.snd

/-- The explicit graph on the ordinal model. -/
def patternGraph : SimpleGraph Model := markedPatternGraph (fun w => w.1) modelCoords modelBoxes

/- ## Extracting alternating segments from a set of full order type -/

/-- The fiber at the first coordinate of a set in a lexicographic product. -/
def firstFiber {A B : Type} (S : Set (A ×ₗ B)) (a : A) : Set B :=
  {b | toLex (a, b) ∈ S}

/-- Bounding the order types of individual fibers and of their index set bounds the sum. -/
theorem type_le_of_firstFiber {A B : Type} [LinearOrder A] [LinearOrder B]
    [WellFoundedLT A] [WellFoundedLT B] (S : Set (A ×ₗ B)) (T : Set A)
    (β : Ordinal.{0}) (hT : ∀ p ∈ S, (ofLex p).1 ∈ T)
    (hβ : ∀ a ∈ T, typeLT (firstFiber S a) ≤ β) : typeLT S ≤ β * typeLT T := by
  let val (p : S) : firstFiber S (ofLex p.val).1 := ⟨(ofLex p.val).2, p.property⟩
  let f (p : S) : T ×ₗ β.ToType := toLex (⟨(ofLex p.val).1, hT _ p.property⟩,
    ToType.mk ⟨typein (α := firstFiber S (ofLex p.val).1) (· < ·) (val p), (typein_lt_type (α :=
      firstFiber S (ofLex p.val).1) (· < ·) (val p)).trans_le (hβ _ (hT _ p.property))⟩)
  have hf : StrictMono f := by
    rintro ⟨⟨a,b⟩,hx⟩ ⟨⟨c,d⟩,hy⟩ h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨e,h⟩
    · exact Prod.Lex.left _ _ h
    · change a = c at e
      subst c
      apply Prod.Lex.right
      apply ToType.mk.strictMono
      apply (typein_lt_typein _).mpr
      exact h
  have bound := (RelEmbedding.ofMonotone f hf).ordinal_type_le
  change typeLT S ≤
    type (Prod.Lex (· < · : T → T → Prop) (· < · : β.ToType → β.ToType → Prop)) at bound
  simpa only [type_prod_lex, type_toType] using bound

private theorem typeSubsetLE {A : Type} [LinearOrder A] [WellFoundedLT A]
    {S T : Set A} (h : S ⊆ T) : typeLT S ≤ typeLT T := by
  have hm : StrictMono (Set.inclusion h) := fun _ _ hxy => hxy
  exact (RelEmbedding.ofMonotone _ hm).ordinal_type_le

/-- Some prefix has many next symbols, each supporting a large set of suffixes. -/
def HasWideLevel {A : Type} [LinearOrder A] [WellFoundedLT A] (κ θ : Ordinal.{0}) :
    (m : ℕ) → Set (Tuple A m) → Prop
  | 0, _ => False
  | m + 1, S => κ ≤ typeLT {a : A | θ ≤ typeLT (firstFiber S a)} ∨
      ∃ a : A, HasWideLevel κ θ m (firstFiber S a)

/-- Color a leaf by the first depth at which its suffix fiber has type below θ. -/
noncomputable def fiberDepth {A : Type} [LinearOrder A] [WellFoundedLT A] (θ : Ordinal.{0}) :
    (m : ℕ) → Set (Tuple A m) → Tuple A m → ℕ
  | 0, _, _ => 0
  | m + 1, S, p => if θ ≤ typeLT (firstFiber S (ofLex p).1) then
        fiberDepth θ m (firstFiber S (ofLex p).1) (ofLex p).2 + 1 else 0

private theorem fiberDepth_le {A : Type} [LinearOrder A] [WellFoundedLT A] (θ : Ordinal.{0})
    (m : ℕ) (S : Set (Tuple A m)) (p : Tuple A m) : fiberDepth θ m S p ≤ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [fiberDepth]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

/-- All leaves of a fixed fiber depth, with their inherited tuple order. -/
def depthSlice {A : Type} [LinearOrder A] [WellFoundedLT A] (θ : Ordinal.{0}) (m : ℕ)
    (S : Set (Tuple A m)) (k : ℕ) : Set (Tuple A m) := S ∩ {p | fiberDepth θ m S p = k}

/-- A thin tree's leaves of each fixed depth fit in a product of bounded type. -/
theorem type_depthSlice_le {A : Type} [LinearOrder A] [WellFoundedLT A]
    {κ θ : Ordinal.{0}} (hκ : 1 ≤ κ) (hθ : 1 ≤ θ * typeLT A)
    (m : ℕ) (S : Set (Tuple A m)) (hs : ¬ HasWideLevel κ θ m S) (k : ℕ) :
    typeLT (depthSlice θ m S k) ≤ (θ * typeLT A) * κ ^ m := by
  induction m generalizing k with
  | zero =>
    have hle : typeLT (depthSlice θ 0 S k) ≤ typeLT (Tuple A 0) :=
      (RelEmbedding.ofMonotone _ (Subtype.strictMono_coe _ : StrictMono
        (Subtype.val : depthSlice θ 0 S k → Tuple A 0))).ordinal_type_le
    simpa only [type_tuple, pow_zero, mul_one] using hle.trans (by simpa only [type_tuple, pow_zero]
      using hθ)
  | succ n ih =>
    let T : Set A := {a | θ ≤ typeLT (firstFiber S a)}
    have hT : typeLT T ≤ κ := (lt_of_not_ge (fun h => hs (Or.inl h))).le
    have hn (a : A) : ¬HasWideLevel κ θ n (firstFiber S a) := fun h => hs (Or.inr ⟨a, h⟩)
    cases k with
    | zero =>
      let R := depthSlice θ (n+1) S 0
      have hα : typeLT (Set.univ : Set A) ≤ typeLT A :=
        OrderIso.Set.univ.toRelIsoLT.toRelEmbedding.ordinal_type_le
      have hb : ∀ a : A, typeLT (firstFiber R a) ≤ θ := by
        intro a
        by_cases ha : a ∈ T
        · have hemp : firstFiber R a = ∅ := by
            ext b
            apply iff_false_intro
            intro hb
            have hz := hb.2
            change fiberDepth θ (n+1) S (toLex (a,b)) = 0 at hz
            simp only [fiberDepth] at hz
            split at hz
            · omega
            · contradiction
          have instLocalAuto5 : IsEmpty (firstFiber R a) :=
            ⟨fun x => by
              simpa only [hemp, Set.mem_empty_iff_false] using x.property⟩
          exact (type_eq_zero_of_empty _).le.trans zero_le
        · exact (typeSubsetLE (show firstFiber R a ⊆ firstFiber S a from fun _ hx => hx.1)).trans
            (lt_of_not_ge ha).le
      have h1 := type_le_of_firstFiber R Set.univ θ (fun _ _ => Set.mem_univ _) (fun a _ => hb a)
      calc
        _ ≤ θ * typeLT (Set.univ : Set A) := h1
        _ ≤ θ * typeLT A := by gcongr
        _ ≤ _ := le_mul_of_one_le_right' (one_le_pow_of_one_le' hκ _)
    | succ k =>
      let R := depthSlice θ (n+1) S (k+1)
      have hfirst : ∀ p ∈ R, (ofLex p).1 ∈ T := by
        rintro ⟨a,b⟩ hp
        by_contra h
        have hk := hp.2
        change fiberDepth θ (n+1) S (toLex (a,b)) = _ at hk
        simp only [fiberDepth] at hk
        split at hk
        · contradiction
        · omega
      have hb (a : A) (ha : a ∈ T) : typeLT (firstFiber R a) ≤ (θ * typeLT A) * κ ^ n := by
        apply le_trans (typeSubsetLE (T := depthSlice θ n (firstFiber S a) k) ?_) (ih _ (hn a) _)
        intro b hb
        refine ⟨hb.1, ?_⟩
        have hk := hb.2
        change fiberDepth θ (n+1) S (toLex (a,b)) = k+1 at hk
        simp only [fiberDepth] at hk
        split at hk
        · exact Nat.succ.inj hk
        · contradiction
      calc
        _ ≤ ((θ * typeLT A) * κ ^ n) * typeLT T := type_le_of_firstFiber R T _ hfirst hb
        _ ≤ ((θ * typeLT A) * κ ^ n) * κ := by gcongr
        _ = _ := by rw [pow_succ, mul_assoc]
/-- Indivisibility turns the finite depth partition into an extraction lemma. -/
theorem wideLevel_of_type {A U : Type} [LinearOrder A] [WellFoundedLT A] [LinearOrder U]
    [WellFoundedLT U] (hU : VertexIndivisible U) {κ θ : Ordinal.{0}} (hκ : 1 ≤ κ)
    (hθ : 1 ≤ θ * typeLT A) (m : ℕ) (S : Set (Tuple A m)) (hemb : typeLT U ≤ typeLT S)
    (hlarge : (θ * typeLT A) * κ ^ m < typeLT U) : HasWideLevel κ θ m S := by
  by_contra hs
  let e := (type_le_iff'.mp hemb).some.orderEmbeddingOfLTEmbedding
  let color (u : U) : Fin (m+1) :=
    ⟨fiberDepth θ m S (e u).val, Nat.lt_succ_of_le (fiberDepth_le θ m S _)⟩
  obtain ⟨f, k, hf⟩ := hU color
  let g (u : U) : depthSlice θ m S k.val :=
    ⟨(e (f u)).val, (e (f u)).property, congrArg Fin.val (hf u)⟩
  have hg : StrictMono g := fun _ _ hab => e.strictMono (f.strictMono hab)
  have ht := (RelEmbedding.ofMonotone g hg).ordinal_type_le
  exact hlarge.not_ge (ht.trans (type_depthSlice_le hκ hθ m S hs k))

/-- Within a large outer block, extract a level with ω^k many choices of the next word,
all of whose suffix fibers still have type at least (ω^ω)^t. -/
theorem wideLevel_words (m k t : ℕ) (S : Set (Tuple (Words ℕ) m))
    (h : ((ω ^ (ω : Ordinal.{0})) ^ (t + 2)) ≤ typeLT S) :
    HasWideLevel (ω ^ k) ((ω ^ (ω : Ordinal.{0})) ^ t) m S := by
  let a : Ordinal.{0} := ω ^ (ω : Ordinal.{0})
  have hw : typeLT (Words ℕ) = a := by
    rw [type_words, type_nat_lt]
    simpa only [type_nat_lt] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)
  have ha : 1 ≤ a := (one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩).le
  let U := Tuple (Words ℕ) (t+2)
  have wU : typeLT U = a^(t+2) := (type_tuple _ _).trans (congrArg (· ^ (t+2)) hw)
  have hI : VertexIndivisible (Words ℕ) := vertexIndivisible_nat.words
    (by rw [type_nat_lt]; exact one_lt_omega0.le)
  apply wideLevel_of_type (hI.tuple (t+2)) (one_le_pow_of_one_le' one_lt_omega0.le k)
      (by rw [hw]; exact one_le_mul (one_le_pow_of_one_le' ha t) ha) m S (wU.trans_le h)
  rw [wU, hw, ← pow_mul]
  have he : ω ^ (k * m) < a := by
    simpa only [opow_natCast] using (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0
      (k*m))
  exact (mul_lt_mul_of_pos_left he (mul_pos (pow_pos (zero_lt_one.trans_le ha) _)
    (zero_lt_one.trans_le ha))).trans_eq
    (by rw [show t+2 = (t+1)+1 from rfl, pow_succ, pow_succ])


/-- Restriction of a set of words to the block of words of one length. -/
def lengthFiber {A : Type} (S : Set (Words A)) (n : ℕ) : Set (Tuple A n) :=
  {t | (⟨n,t⟩ : Words A) ∈ S}

/-- A countable sequence of blocks of uniformly bounded type has type at most β · ω. -/
theorem type_le_of_lengthFiber {A : Type} [LinearOrder A] [WellFoundedLT A]
    (S : Set (Words A)) (β : Ordinal.{0}) (h : ∀ n, typeLT (lengthFiber S n) ≤ β) :
    typeLT S ≤ β * ω := by
  let rank (n : ℕ) (t : lengthFiber S n) : β.ToType :=
    ToType.mk ⟨typein (α := lengthFiber S n) (· < ·) t,
      (typein_lt_type (α := lengthFiber S n) (· < ·) t).trans_le (h n)⟩
  let f (x : S) : ℕ ×ₗ β.ToType := toLex (x.val.1, rank x.val.1 ⟨x.val.2, x.property⟩)
  have hf : StrictMono f := by
    rintro ⟨⟨n,v⟩, hv⟩ ⟨⟨m,w⟩, hw⟩ hlt
    rcases Sigma.Lex.lt_def.mp hlt with nm | ⟨nm, vw⟩
    · exact Prod.Lex.left _ _ nm
    · change n = m at nm
      subst m
      apply Prod.Lex.right
      apply ToType.mk.strictMono
      apply (typein_lt_typein _).mpr
      exact vw
  have bound := (RelEmbedding.ofMonotone f hf).ordinal_type_le
  change typeLT S ≤
    type (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : β.ToType → β.ToType → Prop)) at bound
  simpa only [type_prod_lex, type_nat_lt, type_toType] using bound

/-- A full copy has arbitrarily late outer lengths with fibers of any specified finite
power of ω^ω. Both the length cutoff and the desired fiber rank can be chosen in advance. -/
theorem exists_large_outer_length (S : Set Model) (hS : typeLT S = target) (e b : ℕ) :
    ∃ n > b, (ω ^ (ω : Ordinal.{0})) ^ e ≤ typeLT (lengthFiber S n) := by
  let a : Ordinal.{0} := ω ^ (ω : Ordinal.{0})
  have hw : typeLT (Words ℕ) = a := by
    rw [type_words, type_nat_lt]
    simpa only [type_nat_lt] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)
  have ha : 1 < a := one_lt_opow.mpr ⟨one_lt_omega0, omega0_ne_zero⟩
  let nmax := max b e
  by_contra! h
  have hlen (n : ℕ) : typeLT (lengthFiber S n) ≤ a^nmax := by
    by_cases hb : n ≤ b
    · have hle : typeLT (lengthFiber S n) ≤ typeLT (Tuple (Words ℕ) n) :=
        (RelEmbedding.ofMonotone _ (Subtype.strictMono_coe _ : StrictMono
          (Subtype.val : lengthFiber S n → Tuple (Words ℕ) n))).ordinal_type_le
      rw [type_tuple, hw] at hle
      exact hle.trans (pow_le_pow_right' ha.le (hb.trans (le_max_left _ _)))
    · exact (h n (lt_of_not_ge hb)).le.trans (pow_le_pow_right' ha.le (le_max_right _ _))
  have htop : a ^ (ω : Ordinal.{0}) = target := by
    rw [← type_model]
    change a ^ (ω : Ordinal.{0}) = typeLT (Words (Words ℕ))
    rw [type_words _ (hw.trans_gt ha), hw]
  have homega : ω ≤ a := by
    exact (opow_one (ω : Ordinal.{0})).ge.trans ((opow_le_opow_iff_right one_lt_omega0).mpr
      one_lt_omega0.le)
  have hsmall : a^nmax * ω < target := calc
    a^nmax * ω ≤ a^nmax * a := by gcongr
    _ = a^(nmax+1) := (pow_succ _ _).symm
    _ < a^(ω : Ordinal.{0}) := by
      simpa only [opow_natCast] using (opow_lt_opow_iff_right ha).mpr (natCast_lt_omega0 (nmax+1))
    _ = target := htop
  exact hsmall.not_ge (hS ▸ type_le_of_lengthFiber S (a^nmax) hlen)


/-- A finite game in which every next segment must begin above a freshly supplied cutoff. -/
def PlayDigits (L : Set (List ℕ)) : ℕ → Prop
  | 0 => [] ∈ L
  | d + 1 => ∀ B : ℕ, ∃ (q : ℕ) (more : List ℕ), B < q ∧
      PlayDigits {s | (q :: more) ++ s ∈ L} d

private def tupleLanguage {m : ℕ} (S : Set (Tuple ℕ m)) (p : List ℕ) : Set (List ℕ) :=
  {t | ∃ w ∈ S, tupleList w = p ++ t}

private theorem tupleLanguage_cons {m : ℕ} (S : Set (Tuple ℕ (m + 1))) (a : ℕ) (p : List ℕ) :
    tupleLanguage S (a :: p) = tupleLanguage (firstFiber S a) p := by
  ext t
  constructor
  · rintro ⟨⟨b,w⟩, hw, he⟩
    change b :: tupleList w = a :: (p ++ t) at he
    obtain ⟨rfl, hlist⟩ := List.cons.inj he
    exact ⟨w, hw, hlist⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨toLex (a,w), hw, congrArg (a :: ·) he⟩

private theorem natOmegaPow_strict {a b : ℕ} (h : a < b) :
    (ω : Ordinal.{0}) ^ a < ω ^ b := by
  simpa only [opow_natCast] using
    (opow_lt_opow_iff_right (a := (ω : Ordinal.{0})) one_lt_omega0).mpr
      (show (a : Ordinal.{0}) < (b : Ordinal.{0}) by exact_mod_cast h)

private theorem split_digit_fibers (r m : ℕ) (S : Set (Tuple ℕ (m + 1)))
    (hS : ω ^ (r + 2) ≤ typeLT S) :
    (∃ a : ℕ, ω ^ (r + 2) ≤ typeLT (firstFiber S a)) ∨
      ∀ b : ℕ, ∃ a > b, ω^r ≤ typeLT (firstFiber S a) := by
  classical
  by_contra! hn
  obtain ⟨hchild, B, htail⟩ := hn
  let U := Tuple ℕ (r+2)
  have hu : typeLT U = ω ^ (r + 2) := by rw [type_tuple, type_nat_lt]
  let e := (type_le_iff'.mp (hu.trans_le hS)).some.orderEmbeddingOfLTEmbedding
  let label (u : U) : Fin (B+2) := ⟨min (ofLex (e u).val).1 (B+1), by omega⟩
  obtain ⟨f, k, hf⟩ := vertexIndivisible_nat.tuple (r+2) label
  let R : Set (ℕ ×ₗ Tuple ℕ m) := {p | p ∈ S ∧ min (ofLex p).1 (B+1) = k.val}
  let g (u : U) : R := ⟨(e (f u)).val, (e (f u)).property, congrArg Fin.val (hf u)⟩
  have hg : StrictMono g := fun _ _ hab => e.strictMono (f.strictMono hab)
  have hr : ω ^ (r + 2) ≤ typeLT R := hu ▸ (RelEmbedding.ofMonotone g hg).ordinal_type_le
  have hsub (a : ℕ) : typeLT (firstFiber R a) ≤ typeLT (firstFiber S a) := by
    apply typeSubsetLE
    exact fun _ h => h.1
  by_cases hlow : k.val < B+1
  · have ha : ∀ p ∈ R, (ofLex p).1 ∈ ({k.val} : Set ℕ) := by
      intro p hp
      have h := hp.2
      change (ofLex p).1 = k.val
      omega
    have hbound := type_le_of_firstFiber R {k.val} (typeLT (firstFiber S k.val)) ha (by
      rintro a rfl
      exact hsub _)
    have htype : typeLT ({k.val} : Set ℕ) = 1 := type_eq_one_of_unique _
    rw [htype, mul_one] at hbound
    exact (hchild _).not_ge (hr.trans hbound)
  · have hb (a : ℕ) : typeLT (firstFiber R a) ≤ ω^r := by
      by_cases ha : B < a
      · exact (hsub a).trans (htail a ha).le
      · have hemp : IsEmpty (firstFiber R a) := ⟨by
          rintro ⟨w, hw⟩
          have h := hw.2
          change min a (B+1) = k.val at h
          omega⟩
        exact (type_eq_zero_of_empty _).le.trans zero_le
    have hbound := type_le_of_firstFiber R Set.univ (ω^r) (fun _ _ => Set.mem_univ _) (fun a _ => hb
      a)
    have ht : typeLT (Set.univ : Set ℕ) = ω :=
      OrderIso.Set.univ.toRelIsoLT.ordinalType_congr.trans type_nat_lt
    rw [ht, ← pow_succ] at hbound
    exact (natOmegaPow_strict (show r+1 < r+2 by omega)).not_ge (hr.trans hbound)

private theorem tuple_digit_play (d m : ℕ) (S : Set (Tuple ℕ m)) (hS : ω ^ (2 * d) ≤ typeLT S) :
    ∃ p : List ℕ, PlayDigits (tupleLanguage S p) d := by
  induction d generalizing m with
  | zero =>
    have hpos : 0 < typeLT S := zero_lt_one.trans_le (by simpa using hS)
    have hne : Nonempty S := by
      by_contra! hn
      exact hpos.ne' (type_eq_zero_iff_isEmpty.mpr hn)
    obtain ⟨w⟩ := hne
    exact ⟨tupleList w.val, w.val, w.property, (List.append_nil _).symm⟩
  | succ d ih =>
    induction m with
    | zero =>
      have hb : typeLT S ≤ (1 : Ordinal.{0}) := by
        rcases isEmpty_or_nonempty S with hem | hne
        · exact (type_eq_zero_of_empty _).le.trans zero_le
        · let _ : Subsingleton S := ⟨fun x y => Subtype.ext (Subsingleton.elim (α := Unit) x.val
          y.val)⟩
          exact (type_eq_one_of_unique _).le
      have hle := hS.trans hb
      have hlt := natOmegaPow_strict
        (show 0 < 2*(d+1) by omega)
      simp only [pow_zero] at hlt
      exact (hlt.not_ge hle).elim
    | succ m shrink =>
      rw [show 2*(d+1) = 2*d+2 by omega] at hS
      rcases split_digit_fibers (2*d) m S hS with ⟨a, ha⟩ | hmany
      · obtain ⟨p, hp⟩ := shrink (firstFiber S a) (by simpa only [Nat.mul_add, Nat.mul_one] using
        ha)
        exact ⟨a :: p, (tupleLanguage_cons S a p).symm ▸ hp⟩
      · refine ⟨[], fun B => ?_⟩
        obtain ⟨a, haB, ha⟩ := hmany B
        obtain ⟨p, hp⟩ := ih m (firstFiber S a) ha
        refine ⟨a, p, haB, ?_⟩
        have heq : {s | (a :: p) ++ s ∈ tupleLanguage S []} = tupleLanguage S (a :: p) := rfl
        rwa [heq, tupleLanguage_cons]

/-- A large subset of inner words permits a fixed initial prefix, followed by any prescribed
number of increasingly constrained digit segments from one word of the chosen length. -/
theorem inner_word_play (S : Set (Words ℕ)) (d : ℕ) (hS : ω ^ (2 * d + 2) ≤ typeLT S) :
    ∃ (n : ℕ) (p : List ℕ), PlayDigits
      {t | ∃ w : Tuple ℕ n, (⟨n,w⟩ : Words ℕ) ∈ S ∧ tupleList w = p ++ t} d := by
  have hex : ∃ n, ω ^ (2 * d) ≤ typeLT (lengthFiber S n) := by
    by_contra! hn
    have hb := type_le_of_lengthFiber S (ω ^ (2 * d)) (fun n => (hn n).le)
    rw [← pow_succ] at hb
    exact (natOmegaPow_strict (show 2*d+1 < 2*d+2 by omega)).not_ge (hS.trans hb)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨p, hp⟩ := tuple_digit_play d n (lengthFiber S n) hn
  exact ⟨n, p, hp⟩

/-- Starting from a fixed prefix, the player chooses one segment for each Boolean. The
opponent sets an arbitrary lower bound for its first digit before each choice. -/
def Play : List Bool → (Digits → Prop) → Prop
  | [], K => K []
  | b :: bs, K => ∀ B : ℕ, ∃ q : Digit, ∃ more : Digits, B < q.1 ∧
      hasBox (q :: more) = b ∧ Play bs (fun tail => K ((q :: more) ++ tail))

private theorem play_mono {bs : List Bool} {K L : Digits → Prop}
    (h : Play bs K) (f : ∀ w, K w → L w) : Play bs L := by
  induction bs generalizing K L with
  | nil => exact f [] h
  | cons b bs ih =>
    intro B
    obtain ⟨q, more, hB, hcol, hr⟩ := h B
    exact ⟨q, more, hB, hcol, ih hr (fun t => f ((q :: more) ++ t))⟩

/-- First play a marked segment with a fixed prefix, then respond to all future cutoffs. -/
private def Prepared (bs : List Bool) (K : Digits → Prop) : Prop :=
  ∃ p : Digits, hasBox p = true ∧ Play bs (fun tail => K (p ++ tail))

private theorem prepared_prefix {bs : List Bool} {K : Digits → Prop} (z : Digits)
    (h : Prepared bs (fun t => K (z ++ t))) : Prepared bs K := by
  obtain ⟨p, hp, hg⟩ := h
  exact ⟨z ++ p, by simp [hasBox, List.any_append, show p.any Prod.snd = true from hp],
    play_mono hg (fun w hw => by simpa only [List.append_assoc] using hw)⟩

private theorem prepared_mono {bs : List Bool} {K L : Digits → Prop}
    (h : Prepared bs K) (f : ∀ w, K w → L w) : Prepared bs L := by
  obtain ⟨p, hp, hg⟩ := h
  exact ⟨p, hp, play_mono hg (fun t => f (p ++ t))⟩

/-- The last flexible digit of a level lets the next marked segment start beyond a new
cutoff, even when the following block headers have already been fixed. -/
private theorem play_plain_then_box (r : ℕ) {bs : List Bool} {L : Set (List ℕ)}
    {K : Digits → Prop} (h : PlayDigits L (r + 1))
    (next : ∀ z ∈ L, Prepared bs (fun tail => K (plain z ++ tail))) :
    Play (List.replicate r false ++ true :: bs) K := by
  induction r generalizing L K with
  | zero =>
    intro B
    obtain ⟨q, v, hB, hv⟩ := h B
    have hm : q :: v ∈ L := by simpa [PlayDigits] using hv
    obtain ⟨p, hp, hl⟩ := next _ hm
    refine ⟨(q, false), plain v ++ p, hB, ?_, ?_⟩
    · simp [hasBox, List.any_append, show p.any Prod.snd = true from hp]
    · exact play_mono hl (by simp [plain, List.append_assoc])
  | succ r ih =>
    intro B
    obtain ⟨q, v, hB, hv⟩ := h B
    refine ⟨(q, false), plain v, hB, ?_, ih hv ?_⟩
    · simp [hasBox, plain]
    · intro z hz
      have := next ((q :: v) ++ z) hz
      simpa [plain, List.append_assoc] using this

/-- Each level supplies ordinary segments followed by a segment crossing a marked boundary. -/
def runPlan : List ℕ → List Bool
  | [] => []
  | d :: ds => List.replicate d false ++ true :: runPlan ds

/-- Extract one inner level while preserving a rich suffix for every completed word. -/
private theorem prepare_wide (r : ℕ) (bs : List Bool)
    (θ : Ordinal.{0}) (m : ℕ) (S : Set (Tuple (Words ℕ) m))
    (hw : HasWideLevel (ω ^ (2 * (r + 1) + 2 : ℕ)) θ m S)
    (follow : ∀ {l : ℕ} (T : Set (Tuple (Words ℕ) l)), θ ≤ typeLT T →
      Prepared bs (fun z => ∃ t ∈ T, z = tupleRaw t ++ [(0, true)])) :
    Prepared (List.replicate r false ++ true :: bs)
      (fun z => ∃ t ∈ S, z = tupleRaw t ++ [(0, true)]) := by
  induction m with
  | zero => exact hw.elim
  | succ m ih =>
    rcases hw with h | ⟨a, h⟩
    · let T := {a : Words ℕ | θ ≤ typeLT (firstFiber S a)}
      obtain ⟨n, p, hp⟩ := inner_word_play T (r+1) h
      refine ⟨(n,true) :: plain p, by simp [hasBox], play_plain_then_box r hp ?_⟩
      intro z hz
      obtain ⟨w, hw, he⟩ := hz
      let a : Words ℕ := ⟨n,w⟩
      apply prepared_mono (follow (firstFiber S a) hw)
      intro u hu
      obtain ⟨t, ht, rfl⟩ := hu
      refine ⟨toLex (a,t), ht, ?_⟩
      change (n,true) :: (plain p ++ (plain z ++ (tupleRaw t ++ [(0, true)]))) =
        (wordRaw a ++ tupleRaw t) ++ [(0, true)]
      simp [wordRaw, a, plain, he, List.append_assoc]
    · apply prepared_prefix (wordRaw a)
      apply prepared_mono (ih (firstFiber S a) h)
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨toLex (a,t), ht, by simp [tupleRaw, tupleList, List.append_assoc]⟩

/-- A large fiber supports any prescribed finite sequence of within-level runs. -/
private theorem prepare_runs (ds : List ℕ)
    {m : ℕ} (S : Set (Tuple (Words ℕ) m))
    (h : (ω ^ (ω : Ordinal.{0})) ^ (2 * ds.length) ≤ typeLT S) :
    Prepared (runPlan ds) (fun z => ∃ t ∈ S, z = tupleRaw t ++ [(0, true)]) := by
  induction ds generalizing m with
  | nil =>
    have hn : 0 < typeLT S := lt_of_lt_of_le zero_lt_one (by simpa using h)
    obtain ⟨t⟩ := (type_ne_zero_iff_nonempty.mp hn.ne')
    exact ⟨tupleRaw t.val ++ [(0, true)], by simp [hasBox], ⟨t.val, t.property, by simp⟩⟩
  | cons r rs ih =>
    apply prepare_wide r _ ((ω ^ (ω : Ordinal.{0})) ^ (2 * rs.length)) m S
    · apply wideLevel_words
      simpa [Nat.mul_succ] using h
    · exact fun _ ht => ih _ ht

private theorem play_model
    (S : Set Model) (h : typeLT S = target) (ds : List ℕ) :
    Play (true :: runPlan ds) (fun z => ∃ w ∈ S, modelRaw w = z) := by
  intro B
  obtain ⟨n, hn, ht⟩ := exists_large_outer_length S h (2*ds.length) B
  obtain ⟨p, _, hp⟩ := prepare_runs ds _ ht
  refine ⟨(n,true), p, hn, by simp [hasBox], play_mono hp ?_⟩
  rintro s ⟨t, ht, he⟩
  exact ⟨⟨n,t⟩, ht, by simp [modelRaw, ← he]⟩


private def finish (n : ℕ) : Digits → ℕ
  | [] => n
  | q :: t => finish (n + q.1 + 1) t

private theorem start_le_finish (n : ℕ) (s : Digits) : n ≤ finish n s := by
  induction s generalizing n with
  | nil => exact le_rfl
  | cons q t ih => exact (Nat.le_add_right n (q.1+1)).trans (ih _)

private theorem bounds_positions {a : Digit} {n : ℕ} {xs : Digits} (h : a ∈ positions n xs) :
    n < a.1 ∧ a.1 ≤ finish n xs := by
  induction xs generalizing n with
  | nil => contradiction
  | cons q t ih =>
    obtain ⟨q,b⟩ := q
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by dsimp; omega, start_le_finish _ _⟩
    · obtain ⟨hl, hr⟩ := ih h
      exact ⟨by omega, hr⟩

private theorem positions_append (n : ℕ) (s t : Digits) :
    positions n (s ++ t) = positions n s ++ positions (finish n s) t := by
  induction s generalizing n with
  | nil => rfl
  | cons q s ih => cases q; simp only [List.cons_append, positions, finish, ih]

private theorem hasBox_positions (n : ℕ) (s : Digits) :
    hasBox (positions n s) = hasBox s := by
  induction s generalizing n with
  | nil => rfl
  | cons q s ih =>
    cases q
    simpa only [positions, hasBox, List.any_cons] using congrArg (_ || ·) (ih _)

/-- Split a sequence of turns between the player going first and the player going second. -/
private def turns : List Bool → List Bool × List Bool
  | [] => ([], [])
  | b :: bs => (b :: (turns bs).2, (turns bs).1)

private def AtParity {n : ℕ} (cs : Fin n → Digits) (p : ℕ) (a : Digit) : Prop :=
  ∃ i : Fin n, i.val % 2 = p ∧ a ∈ cs i

private theorem even_cons {n : ℕ} (c : Digits) (cs : Fin n → Digits) (a : Digit) :
    AtParity (Fin.cases c cs) 0 a ↔ a ∈ c ∨ AtParity cs 1 a := by
  constructor
  · rintro ⟨i,hi,ha⟩
    refine Fin.cases (fun hi ha => Or.inl ha) (fun j hj h => Or.inr ⟨j, ?_, h⟩) i hi ha
    change (j.val+1)%2 = 0 at hj
    omega
  · rintro (h | ⟨i, hi, ha⟩)
    · exact ⟨0,rfl,h⟩
    · exact ⟨i.succ, show (i.val+1)%2 = 0 by omega, ha⟩

private theorem odd_cons {n : ℕ} (c : Digits) (cs : Fin n → Digits) (a : Digit) :
    AtParity (Fin.cases c cs) 1 a ↔ AtParity cs 0 a := by
  constructor
  · rintro ⟨i,hi,ha⟩
    refine Fin.cases (fun hi _ => False.elim (by contradiction)) (fun j hj h => ⟨j, ?_, h⟩) i hi ha
    change (j.val+1)%2 = 1 at hj
    omega
  · rintro ⟨i, hi, ha⟩
    exact ⟨i.succ, show (i.val+1)%2 = 1 by omega, ha⟩

/-- The actual coordinate segments produced by two alternating strategies. -/
private structure Segments (bs : List Bool) (X Y : Digits) (floor : ℕ) where
  chunks : Fin bs.length → Digits
  inhabited : ∀ i, chunks i ≠ []
  marks : ∀ i, hasBox (chunks i) = bs.get i
  separated : ∀ i j, i < j → ∀ a ∈ chunks i, ∀ b ∈ chunks j, a.1 < b.1
  above : ∀ i, ∀ a ∈ chunks i, floor < a.1
  left_mem : ∀ a, a ∈ X ↔ AtParity chunks 0 a
  right_mem : ∀ a, a ∈ Y ↔ AtParity chunks 1 a

private theorem interleave (bs : List Bool) {K L : Digits → Prop}
    (x y floor : ℕ) (hx : Play (turns bs).1 K) (hy : Play (turns bs).2 L) :
    ∃ s t, K s ∧ L t ∧ Nonempty (Segments bs (positions x s) (positions y t) floor) := by
  induction bs generalizing K L x y floor with
  | nil =>
    exact ⟨[],[],hx,hy,⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i =>
      i.elim0,
      fun _ => ⟨by simp [positions], fun ⟨i,_⟩ => i.elim0⟩,
      fun _ => ⟨by simp [positions], fun ⟨i,_⟩ => i.elim0⟩⟩⟩⟩
  | cons b bs ih =>
    obtain ⟨q,v,hq,hb,hx'⟩ := hx floor
    let u := q :: v
    let c := positions x u
    let last := finish x u
    have above (a : Digit) (ha : a ∈ c) : floor < a.1 := by
      rcases List.mem_cons.mp ha with rfl | h
      · dsimp; omega
      · have hh := (bounds_positions h).1
        omega
    have hlast : floor < last := by
      have := start_le_finish (x+q.1+1) v
      change floor < finish (x+q.1+1) v
      omega
    obtain ⟨t,s,ht,hs,⟨C⟩⟩ := ih y last last hy hx'
    refine ⟨u ++ s,t,hs,ht,⟨{
      chunks := Fin.cases c C.chunks
      inhabited := Fin.cases (by cases q; simp [c,u,positions]) C.inhabited
      marks := Fin.cases ((hasBox_positions x u).trans hb) C.marks
      separated := ?_
      above := Fin.cases above (fun i a ha => hlast.trans (C.above i a ha))
      left_mem := ?_
      right_mem := ?_ }⟩⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro _ a ha b hb
        exact (bounds_positions ha).2.trans_lt (C.above j b hb)
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · exact fun h => C.separated _ _ (Fin.succ_lt_succ_iff.mp h)
    · intro a
      rw [positions_append, List.mem_append, even_cons]
      exact or_congr_right (C.right_mem a)
    · intro a
      exact (C.left_mem a).trans (odd_cons _ _ _).symm

/-- Coordinates supplied by the chunks of the indicated parity. -/
def runCoords (chunks : Fin 11 → List (ℕ × Bool)) (p : ℕ) : Set ℕ :=
  {z | ∃ i, i.val % 2 = p ∧ ∃ a ∈ chunks i, a.1 = z}

/-- Box coordinates supplied by the chunks of the indicated parity. -/
def runBoxes (chunks : Fin 11 → List (ℕ × Bool)) (p : ℕ) : Set ℕ :=
  {z | ∃ i, i.val % 2 = p ∧ ∃ a ∈ chunks i, a.1 = z ∧ a.2 = true}

/-- Eleven separated nonempty chunks with the prescribed marks realize the graph pattern. -/
theorem markedPattern_of_chunks (chunks : Fin 11 → List (ℕ × Bool))
    (hne : ∀ i, chunks i ≠ []) (hmarks : ∀ i, (chunks i).any Prod.snd = markedRun i)
    (hsep : ∀ i j, i < j → ∀ a ∈ chunks i, ∀ b ∈ chunks j, a.1 < b.1) :
    MarkedPattern (runCoords chunks 0) (runBoxes chunks 0)
      (runCoords chunks 1) (runBoxes chunks 1) := by
  let xs (i : Fin 11) := ((chunks i).map Prod.fst).toFinset
  have hx (i : Fin 11) : (xs i).Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
    exact ⟨a.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
  let cut (j : Fin 10) := (xs j.castSucc).max' (hx j.castSucc)
  have hi {a i} (ha : a ∈ chunks i) : inRun cut i a.1 := by
    constructor
    · intro j hj
      obtain ⟨t, ht, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp
        (Finset.max'_mem (xs j.castSucc) (hx j.castSucc)))
      change (xs j.castSucc).max' _ < _
      rw [← heq]
      apply hsep j.castSucc i _ t ht a ha
      change j.val < i.val
      omega
    · intro j hj
      have eq : j.castSucc = i := Fin.ext hj
      subst i
      exact Finset.le_max' _ _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have same {i j : Fin 11} {a b : ℕ × Bool} (ha : a ∈ chunks i) (hb : b ∈ chunks j)
      (h : a.1 = b.1) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (ne_of_lt (hsep _ _ hij a ha b hb) h).elim
    · exact hij
    · exact (ne_of_lt (hsep _ _ hji b hb a ha) h.symm).elim
  have getMark {i : Fin 11} {a : ℕ × Bool} (ha : a ∈ chunks i) {p : ℕ}
      (hz : a.1 ∈ runBoxes chunks p) : markedRun i = true := by
    obtain ⟨j, _, b, hb, eq, hbox⟩ := hz
    have hji := same ha hb eq.symm
    subst j
    rw [← hmarks]
    exact List.any_eq_true.mpr ⟨b, hb, hbox⟩
  have both (i : Fin 11) : ∃ a ∈ chunks i, markedRun i = true → a.2 = true := by
    by_cases hm : markedRun i = true
    · have hx : (chunks i).any Prod.snd = true := (hmarks i).trans hm
      obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp hx
      exact ⟨a, ha, fun _ => hb⟩
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
      exact ⟨a, ha, fun h => (hm h).elim⟩
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a,ha,h⟩ := both i
    refine ⟨a.1, hi ha, ?_, ?_⟩
    · split <;> rename_i hp
      · exact ⟨i, hp, a, ha, rfl⟩
      · exact ⟨i, by omega, a, ha, rfl⟩
    · intro hm
      split <;> rename_i hp
      · exact ⟨i, hp, a, ha, rfl, h hm⟩
      · exact ⟨i, by omega, a, ha, rfl, h hm⟩
  · rintro _ ⟨i, hp, a, ha, rfl⟩
    exact ⟨i, hp, hi ha, getMark ha⟩
  · rintro _ ⟨i, hp, a, ha, rfl⟩
    exact ⟨i, hp, hi ha, getMark ha⟩


private def flags : List Bool :=
  [true,true,false,false,true,false,true,false,false,true,true]

private theorem coords_of_segments {w : Model} {C : Fin 11 → Digits} {p : ℕ}
    (h : ∀ a, a ∈ positions 0 (modelRaw w) ↔ AtParity C p a) :
    modelCoords w = runCoords C p ∧ modelBoxes w = runBoxes C p := by
  constructor <;> ext z <;> constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,hi,hm⟩ := (h (z,b)).1 hb
    exact ⟨i,hi,(z,b),hm,rfl⟩
  · rintro ⟨i,hi,⟨z,b⟩,hm,rfl⟩
    exact ⟨b,(h _).2 ⟨i,hi,hm⟩⟩
  · intro hz
    obtain ⟨i,hi,hm⟩ := (h (z,true)).1 hz
    exact ⟨i,hi,(z,true),hm,rfl,rfl⟩
  · rintro ⟨i,hi,⟨z,b⟩,hm,rfl,rfl⟩
    exact (h _).2 ⟨i,hi,hm⟩

/-- Every subset having the order type of the whole model contains an edge of the pattern. -/
theorem pattern_edge_of_full_type (S : Set Model) (hS : typeLT S = target) :
    ∃ x ∈ S, ∃ y ∈ S, patternGraph.Adj x y := by
  let K z := ∃ w ∈ S, modelRaw w = z
  have hx : Play (turns flags).1 K := play_model S hS [1,0,1]
  have hy : Play (turns flags).2 K := play_model S hS [3]
  obtain ⟨s,t,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨C⟩⟩ := interleave flags 0 0 0 hx hy
  have hpat := markedPattern_of_chunks C.chunks C.inhabited (fun i => ?_) C.separated
  case refine_1 =>
    exact (C.marks i).trans (by fin_cases i <;> rfl)
  obtain ⟨ex,bx⟩ := coords_of_segments C.left_mem
  obtain ⟨ey,by'⟩ := coords_of_segments C.right_mem
  rw [← ex, ← bx, ← ey, ← by'] at hpat
  have hy0 : (y.1+1,true) ∈ positions 0 (modelRaw y) := by
    simp [modelRaw, positions]
  obtain ⟨i, hi, hiy⟩ := (C.right_mem _).1 hy0
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (C.inhabited (0 : Fin 11))
  have hlt : (0 : Fin 11) < i := by change 0 < i.val; omega
  have hxy := C.separated _ _ hlt a ha (y.1+1,true) hiy
  have ha' := (C.left_mem a).2 ⟨(0 : Fin 11),rfl,ha⟩
  have hm : x.1+1 ≤ a.1 := by
    change a ∈ (0 + x.1 + 1,true) :: _ at ha'
    rcases List.mem_cons.mp ha' with rfl | h
    · simp
    · exact le_of_lt (by simpa only [Nat.zero_add] using (bounds_positions h).1)
  have hfirst : x.1 < y.1 := by change a.1 < y.1+1 at hxy; omega
  exact ⟨x,hx,y,hy,fun he => hfirst.ne (congrArg Sigma.fst he), Or.inl ⟨hfirst,hpat⟩⟩

theorem patternGraph_no_independentCopy : ¬ IndependentCopy patternGraph := by
  intro h
  obtain ⟨s, hs, ht⟩ := (independentCopy_iff patternGraph).mp h
  obtain ⟨x,hx,y,hy,hxy⟩ := pattern_edge_of_full_type s (ht.trans type_model)
  exact (patternGraph.isIndepSet_iff.mp hs) hx hy hxy.ne hxy

/- ## Exclusion of a blue five-clique -/

private structure RunData where
  cut : Fin 10 → ℕ
  point : Fin 11 → ℕ
deriving Inhabited

private def RunData.Valid (d : RunData) (X A Y B : Set ℕ) : Prop :=
  (∀ i : Fin 11, inRun d.cut i (d.point i) ∧
    (if i.val % 2 = 0 then d.point i ∈ X else d.point i ∈ Y) ∧
    (markedRun i = true → if i.val % 2 = 0 then d.point i ∈ A else d.point i ∈ B)) ∧
  (∀ z ∈ X, ∃ i : Fin 11, i.val % 2 = 0 ∧ inRun d.cut i z ∧ (z ∈ A → markedRun i = true)) ∧
  (∀ z ∈ Y, ∃ i : Fin 11, i.val % 2 = 1 ∧ inRun d.cut i z ∧ (z ∈ B → markedRun i = true))

private theorem MarkedPattern.data {X A Y B : Set ℕ} (h : MarkedPattern X A Y B) :
    ∃ d : RunData, d.Valid X A Y B := by
  obtain ⟨cut, hs, hx, hy⟩ := h
  choose point hp using hs
  exact ⟨⟨cut, point⟩, hp, hx, hy⟩

private def evenSlots (marked : Bool) (c : Fin 10 → ℕ) (z : ℕ) : Prop :=
  if marked then
    z < c 0 ∨ (c 3 < z ∧ z < c 4) ∨ (c 5 < z ∧ z < c 6) ∨ c 9 < z
  else
    z < c 0 ∨ (c 1 < z ∧ z < c 2) ∨ (c 3 < z ∧ z < c 4) ∨
      (c 5 < z ∧ z < c 6) ∨ (c 7 < z ∧ z < c 8) ∨ c 9 < z

private def oddSlots (marked : Bool) (c : Fin 10 → ℕ) (z : ℕ) : Prop :=
  if marked then
    (c 0 < z ∧ z < c 1) ∨ (c 8 < z ∧ z < c 9)
  else
    (c 0 < z ∧ z < c 1) ∨ (c 2 < z ∧ z < c 3) ∨ (c 4 < z ∧ z < c 5) ∨
      (c 6 < z ∧ z < c 7) ∨ (c 8 < z ∧ z < c 9)

private theorem evenSlots_of_run (m : Bool) (c : Fin 10 → ℕ) (z : ℕ)
    (h : ∃ i : Fin 11, i.val % 2 = 0 ∧ inRun c i z ∧ (m = true → markedRun i = true)) :
    evenSlots m (fun k => 2 * c k + 1) (2 * z) := by
  obtain ⟨i, hi, hr, hm⟩ := h
  cases m <;> fin_cases i <;>
    simp_all [evenSlots, inRun, markedRun, Fin.forall_fin_succ] <;> omega

private theorem oddSlots_of_run (m : Bool) (c : Fin 10 → ℕ) (z : ℕ)
    (h : ∃ i : Fin 11, i.val % 2 = 1 ∧ inRun c i z ∧ (m = true → markedRun i = true)) :
    oddSlots m (fun k => 2 * c k + 1) (2 * z) := by
  obtain ⟨i, hi, hr, hm⟩ := h
  cases m <;> fin_cases i <;>
    simp_all [oddSlots, inRun, markedRun, Fin.forall_fin_succ] <;> omega

/-- Cuts are doubled and shifted by one, and sample coordinates are doubled, so
every interval boundary becomes a strict inequality. -/
private structure FiveRuns where
  c : Fin 5 → Fin 5 → Fin 10 → ℕ
  p : Fin 5 → Fin 5 → Fin 11 → ℕ
  before (i j : Fin 5) (k : Fin 10) (h : i < j) : p i j k.castSucc < c i j k
  after (i j : Fin 5) (k : Fin 10) (h : i < j) : c i j k < p i j k.succ
  left (i j a b : Fin 5) (r : Fin 11) (hij : i < j) (hab : a < b)
    (howner : (if r.val % 2 = 0 then i else j) = a) :
    evenSlots (markedRun r) (c a b) (p i j r)
  right (i j a b : Fin 5) (r : Fin 11) (hij : i < j) (hab : a < b)
    (howner : (if r.val % 2 = 0 then i else j) = b) :
    oddSlots (markedRun r) (c a b) (p i j r)

private theorem runsOfFive {V : Type*} (coord box : V → Set ℕ) (v : Fin 5 → V)
    (h : ∀ i j, i < j → MarkedPattern (coord (v i)) (box (v i)) (coord (v j)) (box (v j))) :
    Nonempty FiveRuns := by
  classical
  have H (i j : Fin 5) : ∃ d : RunData, i < j →
      d.Valid (coord (v i)) (box (v i)) (coord (v j)) (box (v j)) := by
    by_cases hij : i < j
    · obtain ⟨d, hd⟩ := (h i j hij).data
      exact ⟨d, fun _ => hd⟩
    · exact ⟨default, fun h' => (hij h').elim⟩
  choose d hd using H
  refine ⟨⟨fun i j k => 2 * (d i j).cut k + 1, fun i j k => 2 * (d i j).point k, ?_, ?_, ?_, ?_⟩⟩
  · intro i j k hij
    have := ((hd i j hij).1 k.castSucc).1.2 k rfl
    omega
  · intro i j k hij
    have := ((hd i j hij).1 k.succ).1.1 k rfl
    omega
  · intro i j a b r hij hab ho
    apply evenSlots_of_run
    obtain ⟨_, hmem, hmark⟩ := (hd i j hij).1 r
    let z := (d i j).point r
    have hx : z ∈ coord (v a) := by
      split at ho <;> rename_i he <;> subst a <;> simpa [z, he] using hmem
    obtain ⟨s, hs, hr, hb⟩ := (hd a b hab).2.1 z hx
    refine ⟨s, hs, hr, fun hm => hb ?_⟩
    split at ho <;> rename_i he <;> subst a <;> simpa [z, he] using hmark hm
  · intro i j a b r hij hab ho
    apply oddSlots_of_run
    obtain ⟨_, hmem, hmark⟩ := (hd i j hij).1 r
    let z := (d i j).point r
    have hy : z ∈ coord (v b) := by
      split at ho <;> rename_i he <;> subst b <;> simpa [z, he] using hmem
    obtain ⟨s, hs, hr, hb⟩ := (hd a b hab).2.2 z hy
    refine ⟨s, hs, hr, fun hm => hb ?_⟩
    split at ho <;> rename_i he <;> subst b <;> simpa [z, he] using hmark hm

/- Straight-line arithmetic certificate for the empty intersection of the ten pair constraints.
The indices name sample coordinates and cuts in the five diagrams. -/
set_option maxHeartbeats 5000000 in
-- Checking the arithmetic certificate requires many separate case splits.
set_option maxRecDepth 32000 in
private theorem incompatibleSamples (p : Nat → Nat)
 (ℎ0 : p 0 < p 94)
 (ℎ1 : p 94 < p 1)
 (ℎ2 : p 1 < p 95)
 (ℎ3 : p 95 < p 2)
 (ℎ4 : p 2 < p 96)
 (ℎ5 : p 96 < p 3)
 (ℎ6 : p 3 < p 97)
 (ℎ7 : p 97 < p 4)
 (ℎ8 : p 4 < p 98)
 (ℎ9 : p 98 < p 5)
 (ℎ10 : p 5 < p 99)
 (ℎ11 : p 99 < p 6)
 (ℎ12 : p 6 < p 100)
 (ℎ13 : p 100 < p 7)
 (ℎ14 : p 7 < p 101)
 (ℎ15 : p 101 < p 8)
 (ℎ16 : p 8 < p 102)
 (ℎ17 : p 102 < p 9)
 (ℎ18 : p 10 < p 103)
 (ℎ19 : p 103 < p 11)
 (ℎ20 : p 11 < p 104)
 (ℎ21 : p 104 < p 12)
 (ℎ22 : p 12 < p 105)
 (ℎ23 : p 105 < p 13)
 (ℎ24 : p 13 < p 106)
 (ℎ25 : p 106 < p 14)
 (ℎ26 : p 14 < p 107)
 (ℎ27 : p 107 < p 15)
 (ℎ28 : p 15 < p 108)
 (ℎ29 : p 108 < p 16)
 (ℎ30 : p 16 < p 109)
 (ℎ31 : p 109 < p 17)
 (ℎ32 : p 17 < p 110)
 (ℎ33 : p 110 < p 18)
 (ℎ34 : p 18 < p 111)
 (ℎ35 : p 111 < p 19)
 (ℎ36 : p 20 < p 112)
 (ℎ37 : p 112 < p 21)
 (ℎ38 : p 21 < p 113)
 (ℎ39 : p 113 < p 22)
 (ℎ40 : p 22 < p 114)
 (ℎ41 : p 114 < p 23)
 (ℎ42 : p 23 < p 115)
 (ℎ43 : p 115 < p 24)
 (ℎ44 : p 24 < p 116)
 (ℎ45 : p 116 < p 25)
 (ℎ46 : p 25 < p 117)
 (ℎ47 : p 117 < p 26)
 (ℎ48 : p 26 < p 118)
 (ℎ49 : p 118 < p 27)
 (ℎ50 : p 27 < p 119)
 (ℎ51 : p 119 < p 28)
 (ℎ52 : p 28 < p 120)
 (ℎ53 : p 120 < p 29)
 (ℎ54 : p 121 < p 30)
 (ℎ55 : p 30 < p 122)
 (ℎ56 : p 122 < p 31)
 (ℎ57 : p 31 < p 123)
 (ℎ58 : p 123 < p 32)
 (ℎ59 : p 32 < p 124)
 (ℎ60 : p 124 < p 33)
 (ℎ61 : p 33 < p 125)
 (ℎ62 : p 125 < p 34)
 (ℎ63 : p 34 < p 126)
 (ℎ64 : p 126 < p 35)
 (ℎ65 : p 35 < p 127)
 (ℎ66 : p 127 < p 36)
 (ℎ67 : p 36 < p 128)
 (ℎ68 : p 128 < p 37)
 (ℎ69 : p 37 < p 129)
 (ℎ70 : p 130 < p 38)
 (ℎ71 : p 38 < p 131)
 (ℎ72 : p 131 < p 39)
 (ℎ73 : p 39 < p 133)
 (ℎ74 : p 133 < p 40)
 (ℎ75 : p 40 < p 134)
 (ℎ76 : p 134 < p 41)
 (ℎ77 : p 41 < p 135)
 (ℎ78 : p 135 < p 42)
 (ℎ79 : p 42 < p 136)
 (ℎ80 : p 136 < p 43)
 (ℎ81 : p 43 < p 137)
 (ℎ82 : p 137 < p 44)
 (ℎ83 : p 44 < p 138)
 (ℎ84 : p 138 < p 45)
 (ℎ85 : p 45 < p 139)
 (ℎ86 : p 139 < p 46)
 (ℎ87 : p 46 < p 140)
 (ℎ88 : p 140 < p 47)
 (ℎ89 : p 47 < p 132)
 (ℎ90 : p 48 < p 141)
 (ℎ91 : p 141 < p 49)
 (ℎ92 : p 49 < p 142)
 (ℎ93 : p 142 < p 50)
 (ℎ94 : p 50 < p 143)
 (ℎ95 : p 143 < p 51)
 (ℎ96 : p 51 < p 144)
 (ℎ97 : p 144 < p 52)
 (ℎ98 : p 52 < p 145)
 (ℎ99 : p 145 < p 53)
 (ℎ100 : p 53 < p 146)
 (ℎ101 : p 146 < p 54)
 (ℎ102 : p 54 < p 147)
 (ℎ103 : p 147 < p 55)
 (ℎ104 : p 55 < p 148)
 (ℎ105 : p 148 < p 56)
 (ℎ106 : p 56 < p 149)
 (ℎ107 : p 149 < p 57)
 (ℎ108 : p 150 < p 58)
 (ℎ109 : p 58 < p 151)
 (ℎ110 : p 151 < p 59)
 (ℎ111 : p 59 < p 152)
 (ℎ112 : p 152 < p 60)
 (ℎ113 : p 60 < p 153)
 (ℎ114 : p 153 < p 61)
 (ℎ115 : p 61 < p 154)
 (ℎ116 : p 154 < p 62)
 (ℎ117 : p 62 < p 155)
 (ℎ118 : p 155 < p 63)
 (ℎ119 : p 63 < p 156)
 (ℎ120 : p 156 < p 64)
 (ℎ121 : p 64 < p 157)
 (ℎ122 : p 157 < p 65)
 (ℎ123 : p 65 < p 158)
 (ℎ124 : p 159 < p 66)
 (ℎ125 : p 66 < p 160)
 (ℎ126 : p 160 < p 67)
 (ℎ127 : p 67 < p 162)
 (ℎ128 : p 162 < p 68)
 (ℎ129 : p 68 < p 163)
 (ℎ130 : p 163 < p 69)
 (ℎ131 : p 69 < p 164)
 (ℎ132 : p 164 < p 70)
 (ℎ133 : p 70 < p 165)
 (ℎ134 : p 165 < p 71)
 (ℎ135 : p 71 < p 166)
 (ℎ136 : p 166 < p 72)
 (ℎ137 : p 72 < p 167)
 (ℎ138 : p 167 < p 73)
 (ℎ139 : p 73 < p 168)
 (ℎ140 : p 168 < p 74)
 (ℎ141 : p 74 < p 169)
 (ℎ142 : p 169 < p 75)
 (ℎ143 : p 75 < p 161)
 (ℎ144 : p 170 < p 76)
 (ℎ145 : p 76 < p 171)
 (ℎ146 : p 171 < p 77)
 (ℎ147 : p 77 < p 172)
 (ℎ148 : p 172 < p 78)
 (ℎ149 : p 78 < p 173)
 (ℎ150 : p 173 < p 79)
 (ℎ151 : p 79 < p 174)
 (ℎ152 : p 174 < p 80)
 (ℎ153 : p 80 < p 175)
 (ℎ154 : p 175 < p 81)
 (ℎ155 : p 81 < p 176)
 (ℎ156 : p 176 < p 82)
 (ℎ157 : p 82 < p 177)
 (ℎ158 : p 177 < p 83)
 (ℎ159 : p 83 < p 178)
 (ℎ160 : p 179 < p 84)
 (ℎ161 : p 84 < p 180)
 (ℎ162 : p 180 < p 85)
 (ℎ163 : p 85 < p 182)
 (ℎ164 : p 182 < p 86)
 (ℎ165 : p 86 < p 183)
 (ℎ166 : p 183 < p 87)
 (ℎ167 : p 87 < p 184)
 (ℎ168 : p 184 < p 88)
 (ℎ169 : p 88 < p 185)
 (ℎ170 : p 185 < p 89)
 (ℎ171 : p 89 < p 186)
 (ℎ172 : p 186 < p 90)
 (ℎ173 : p 90 < p 187)
 (ℎ174 : p 187 < p 91)
 (ℎ175 : p 91 < p 188)
 (ℎ176 : p 188 < p 92)
 (ℎ177 : p 92 < p 189)
 (ℎ178 : p 189 < p 93)
 (ℎ179 : p 93 < p 181)
 (ℎ180 : (p 104 < p 0 ∨ (p 1 < p 104 ∧ p 104 < p 2) ∨ (p 3 < p 104 ∧ p 104 < p 4) ∨
     (p 5 < p 104 ∧ p 104 < p 6) ∨ (p 7 < p 104 ∧ p 104 < p 8) ∨ p 9 < p 104))
 (ℎ181 : (p 110 < p 0 ∨ (p 1 < p 110 ∧ p 110 < p 2) ∨ (p 3 < p 110 ∧ p 110 < p 4) ∨
     (p 5 < p 110 ∧ p 110 < p 6) ∨ (p 7 < p 110 ∧ p 110 < p 8) ∨ p 9 < p 110))
 (ℎ182 : (p 113 < p 0 ∨ (p 1 < p 113 ∧ p 113 < p 2) ∨ (p 3 < p 113 ∧ p 113 < p 4) ∨
     (p 5 < p 113 ∧ p 113 < p 6) ∨ (p 7 < p 113 ∧ p 113 < p 8) ∨ p 9 < p 113))
 (ℎ183 : (p 119 < p 0 ∨ (p 1 < p 119 ∧ p 119 < p 2) ∨ (p 3 < p 119 ∧ p 119 < p 4) ∨
     (p 5 < p 119 ∧ p 119 < p 6) ∨ (p 7 < p 119 ∧ p 119 < p 8) ∨ p 9 < p 119))
 (ℎ184 : (p 124 < p 0 ∨ (p 3 < p 124 ∧ p 124 < p 4) ∨ (p 5 < p 124 ∧ p 124 < p 6) ∨ p 9 < p 124))
 (ℎ185 : ((p 0 < p 130 ∧ p 130 < p 1) ∨ (p 8 < p 130 ∧ p 130 < p 9)))
 (ℎ186 : ((p 0 < p 132 ∧ p 132 < p 1) ∨ (p 8 < p 132 ∧ p 132 < p 9)))
 (ℎ187 : ((p 0 < p 153 ∧ p 153 < p 1) ∨ (p 8 < p 153 ∧ p 153 < p 9)))
 (ℎ188 : ((p 0 < p 155 ∧ p 155 < p 1) ∨ (p 8 < p 155 ∧ p 155 < p 9)))
 (ℎ189 : (p 95 < p 10 ∨ (p 11 < p 95 ∧ p 95 < p 12) ∨ (p 13 < p 95 ∧ p 95 < p 14) ∨
     (p 15 < p 95 ∧ p 95 < p 16) ∨ (p 17 < p 95 ∧ p 95 < p 18) ∨ p 19 < p 95))
 (ℎ190 : (p 101 < p 10 ∨ (p 11 < p 101 ∧ p 101 < p 12) ∨ (p 13 < p 101 ∧ p 101 < p 14) ∨
     (p 15 < p 101 ∧ p 101 < p 16) ∨ (p 17 < p 101 ∧ p 101 < p 18) ∨ p 19 < p 101))
 (ℎ191 : (p 113 < p 10 ∨ (p 11 < p 113 ∧ p 113 < p 12) ∨ (p 13 < p 113 ∧ p 113 < p 14) ∨
     (p 15 < p 113 ∧ p 113 < p 16) ∨ (p 17 < p 113 ∧ p 113 < p 18) ∨ p 19 < p 113))
 (ℎ192 : (p 115 < p 10 ∨ (p 13 < p 115 ∧ p 115 < p 14) ∨ (p 15 < p 115 ∧ p 115 < p 16) ∨
     p 19 < p 115))
 (ℎ193 : (p 117 < p 10 ∨ (p 13 < p 117 ∧ p 117 < p 14) ∨ (p 15 < p 117 ∧ p 117 < p 16) ∨
     p 19 < p 117))
 (ℎ194 : (p 119 < p 10 ∨ (p 11 < p 119 ∧ p 119 < p 12) ∨ (p 13 < p 119 ∧ p 119 < p 14) ∨
     (p 15 < p 119 ∧ p 119 < p 16) ∨ (p 17 < p 119 ∧ p 119 < p 18) ∨ p 19 < p 119))
 (ℎ195 : ((p 10 < p 159 ∧ p 159 < p 11) ∨ (p 18 < p 159 ∧ p 159 < p 19)))
 (ℎ196 : ((p 10 < p 161 ∧ p 161 < p 11) ∨ (p 18 < p 161 ∧ p 161 < p 19)))
 (ℎ197 : ((p 10 < p 173 ∧ p 173 < p 11) ∨ (p 18 < p 173 ∧ p 173 < p 19)))
 (ℎ198 : ((p 10 < p 175 ∧ p 175 < p 11) ∨ (p 18 < p 175 ∧ p 175 < p 19)))
 (ℎ199 : (p 95 < p 20 ∨ (p 21 < p 95 ∧ p 95 < p 22) ∨ (p 23 < p 95 ∧ p 95 < p 24) ∨
     (p 25 < p 95 ∧ p 95 < p 26) ∨ (p 27 < p 95 ∧ p 95 < p 28) ∨ p 29 < p 95))
 (ℎ200 : (p 101 < p 20 ∨ (p 21 < p 101 ∧ p 101 < p 22) ∨ (p 23 < p 101 ∧ p 101 < p 24) ∨
     (p 25 < p 101 ∧ p 101 < p 26) ∨ (p 27 < p 101 ∧ p 101 < p 28) ∨ p 29 < p 101))
 (ℎ201 : (p 124 < p 20 ∨ (p 23 < p 124 ∧ p 124 < p 24) ∨ (p 25 < p 124 ∧ p 124 < p 26) ∨
     p 29 < p 124))
 (ℎ202 : (p 126 < p 20 ∨ (p 23 < p 126 ∧ p 126 < p 24) ∨ (p 25 < p 126 ∧ p 126 < p 26) ∨
     p 29 < p 126))
 (ℎ203 : ((p 20 < p 179 ∧ p 179 < p 21) ∨ (p 28 < p 179 ∧ p 179 < p 29)))
 (ℎ204 : ((p 20 < p 184 ∧ p 184 < p 21) ∨ (p 28 < p 184 ∧ p 184 < p 29)))
 (ℎ205 : ((p 20 < p 186 ∧ p 186 < p 21) ∨ (p 28 < p 186 ∧ p 186 < p 29)))
 (ℎ206 : ((p 20 < p 181 ∧ p 181 < p 21) ∨ (p 28 < p 181 ∧ p 181 < p 29)))
 (ℎ207 : (p 96 < p 38 ∨ (p 39 < p 96 ∧ p 96 < p 40) ∨ (p 41 < p 96 ∧ p 96 < p 42) ∨
     (p 43 < p 96 ∧ p 96 < p 44) ∨ (p 45 < p 96 ∧ p 96 < p 46) ∨ p 47 < p 96))
 (ℎ208 : (p 100 < p 38 ∨ (p 39 < p 100 ∧ p 100 < p 40) ∨ (p 41 < p 100 ∧ p 100 < p 42) ∨
     (p 43 < p 100 ∧ p 100 < p 44) ∨ (p 45 < p 100 ∧ p 100 < p 46) ∨ p 47 < p 100))
 (ℎ209 : (p 142 < p 38 ∨ (p 39 < p 142 ∧ p 142 < p 40) ∨ (p 41 < p 142 ∧ p 142 < p 42) ∨
     (p 43 < p 142 ∧ p 142 < p 44) ∨ (p 45 < p 142 ∧ p 142 < p 46) ∨ p 47 < p 142))
 (ℎ210 : (p 148 < p 38 ∨ (p 39 < p 148 ∧ p 148 < p 40) ∨ (p 41 < p 148 ∧ p 148 < p 42) ∨
     (p 43 < p 148 ∧ p 148 < p 44) ∨ (p 45 < p 148 ∧ p 148 < p 46) ∨ p 47 < p 148))
 (ℎ211 : ((p 38 < p 159 ∧ p 159 < p 39) ∨ (p 46 < p 159 ∧ p 159 < p 47)))
 (ℎ212 : ((p 38 < p 164 ∧ p 164 < p 39) ∨ (p 46 < p 164 ∧ p 164 < p 47)))
 (ℎ213 : ((p 38 < p 166 ∧ p 166 < p 39) ∨ (p 46 < p 166 ∧ p 166 < p 47)))
 (ℎ214 : ((p 38 < p 161 ∧ p 161 < p 39) ∨ (p 46 < p 161 ∧ p 161 < p 47)))
 (ℎ215 : ((p 38 < p 173 ∧ p 173 < p 39) ∨ (p 46 < p 173 ∧ p 173 < p 47)))
 (ℎ216 : ((p 38 < p 175 ∧ p 175 < p 39) ∨ (p 46 < p 175 ∧ p 175 < p 47)))
 (ℎ217 : (p 96 < p 48 ∨ (p 49 < p 96 ∧ p 96 < p 50) ∨ (p 51 < p 96 ∧ p 96 < p 52) ∨
     (p 53 < p 96 ∧ p 96 < p 54) ∨ (p 55 < p 96 ∧ p 96 < p 56) ∨ p 57 < p 96))
 (ℎ218 : (p 100 < p 48 ∨ (p 49 < p 100 ∧ p 100 < p 50) ∨ (p 51 < p 100 ∧ p 100 < p 52) ∨
     (p 53 < p 100 ∧ p 100 < p 54) ∨ (p 55 < p 100 ∧ p 100 < p 56) ∨ p 57 < p 100))
 (ℎ219 : (p 153 < p 48 ∨ (p 51 < p 153 ∧ p 153 < p 52) ∨ (p 53 < p 153 ∧ p 153 < p 54) ∨
     p 57 < p 153))
 (ℎ220 : (p 155 < p 48 ∨ (p 51 < p 155 ∧ p 155 < p 52) ∨ (p 53 < p 155 ∧ p 155 < p 54) ∨
     p 57 < p 155))
 (ℎ221 : ((p 48 < p 179 ∧ p 179 < p 49) ∨ (p 56 < p 179 ∧ p 179 < p 57)))
 (ℎ222 : ((p 48 < p 184 ∧ p 184 < p 49) ∨ (p 56 < p 184 ∧ p 184 < p 57)))
 (ℎ223 : ((p 48 < p 186 ∧ p 186 < p 49) ∨ (p 56 < p 186 ∧ p 186 < p 57)))
 (ℎ224 : ((p 48 < p 181 ∧ p 181 < p 49) ∨ (p 56 < p 181 ∧ p 181 < p 57)))
 (ℎ225 : (p 105 < p 66 ∨ (p 67 < p 105 ∧ p 105 < p 68) ∨ (p 69 < p 105 ∧ p 105 < p 70) ∨
     (p 71 < p 105 ∧ p 105 < p 72) ∨ (p 73 < p 105 ∧ p 105 < p 74) ∨ p 75 < p 105))
 (ℎ226 : (p 109 < p 66 ∨ (p 67 < p 109 ∧ p 109 < p 68) ∨ (p 69 < p 109 ∧ p 109 < p 70) ∨
     (p 71 < p 109 ∧ p 109 < p 72) ∨ (p 73 < p 109 ∧ p 109 < p 74) ∨ p 75 < p 109))
 (ℎ227 : (p 173 < p 66 ∨ (p 69 < p 173 ∧ p 173 < p 70) ∨ (p 71 < p 173 ∧ p 173 < p 72) ∨
     p 75 < p 173))
 (ℎ228 : (p 175 < p 66 ∨ (p 69 < p 175 ∧ p 175 < p 70) ∨ (p 71 < p 175 ∧ p 175 < p 72) ∨
     p 75 < p 175))
 (ℎ229 : ((p 66 < p 116 ∧ p 116 < p 67) ∨ (p 68 < p 116 ∧ p 116 < p 69) ∨
     (p 70 < p 116 ∧ p 116 < p 71) ∨ (p 72 < p 116 ∧ p 116 < p 73) ∨ (p 74 < p 116 ∧ p 116 < p 75)))
 (ℎ230 : ((p 66 < p 143 ∧ p 143 < p 67) ∨ (p 68 < p 143 ∧ p 143 < p 69) ∨
     (p 70 < p 143 ∧ p 143 < p 71) ∨ (p 72 < p 143 ∧ p 143 < p 73) ∨ (p 74 < p 143 ∧ p 143 < p 75)))
 (ℎ231 : ((p 66 < p 147 ∧ p 147 < p 67) ∨ (p 68 < p 147 ∧ p 147 < p 69) ∨
     (p 70 < p 147 ∧ p 147 < p 71) ∨ (p 72 < p 147 ∧ p 147 < p 73) ∨ (p 74 < p 147 ∧ p 147 < p 75)))
 (ℎ232 : ((p 66 < p 179 ∧ p 179 < p 67) ∨ (p 74 < p 179 ∧ p 179 < p 75)))
 (ℎ233 : ((p 66 < p 184 ∧ p 184 < p 67) ∨ (p 74 < p 184 ∧ p 184 < p 75)))
 (ℎ234 : ((p 66 < p 186 ∧ p 186 < p 67) ∨ (p 74 < p 186 ∧ p 186 < p 75)))
 (ℎ235 : ((p 66 < p 181 ∧ p 181 < p 67) ∨ (p 74 < p 181 ∧ p 181 < p 75)))
 (ℎ236 : (p 114 < p 84 ∨ (p 85 < p 114 ∧ p 114 < p 86) ∨ (p 87 < p 114 ∧ p 114 < p 88) ∨
     (p 89 < p 114 ∧ p 114 < p 90) ∨ (p 91 < p 114 ∧ p 114 < p 92) ∨ p 93 < p 114))
 (ℎ237 : (p 118 < p 84 ∨ (p 85 < p 118 ∧ p 118 < p 86) ∨ (p 87 < p 118 ∧ p 118 < p 88) ∨
     (p 89 < p 118 ∧ p 118 < p 90) ∨ (p 91 < p 118 ∧ p 118 < p 92) ∨ p 93 < p 118))
 (ℎ238 : (p 143 < p 84 ∨ (p 85 < p 143 ∧ p 143 < p 86) ∨ (p 87 < p 143 ∧ p 143 < p 88) ∨
     (p 89 < p 143 ∧ p 143 < p 90) ∨ (p 91 < p 143 ∧ p 143 < p 92) ∨ p 93 < p 143))
 (ℎ239 : (p 147 < p 84 ∨ (p 85 < p 147 ∧ p 147 < p 86) ∨ (p 87 < p 147 ∧ p 147 < p 88) ∨
     (p 89 < p 147 ∧ p 147 < p 90) ∨ (p 91 < p 147 ∧ p 147 < p 92) ∨ p 93 < p 147))
 (ℎ240 : ((p 84 < p 121 ∧ p 121 < p 85) ∨ (p 92 < p 121 ∧ p 121 < p 93)))
 (ℎ241 : ((p 84 < p 125 ∧ p 125 < p 85) ∨ (p 86 < p 125 ∧ p 125 < p 87) ∨
     (p 88 < p 125 ∧ p 125 < p 89) ∨ (p 90 < p 125 ∧ p 125 < p 91) ∨ (p 92 < p 125 ∧ p 125 < p 93)))
 (ℎ242 : ((p 84 < p 129 ∧ p 129 < p 85) ∨ (p 92 < p 129 ∧ p 129 < p 93)))
 (ℎ243 : ((p 84 < p 150 ∧ p 150 < p 85) ∨ (p 92 < p 150 ∧ p 150 < p 93)))
 (ℎ244 : ((p 84 < p 154 ∧ p 154 < p 85) ∨ (p 86 < p 154 ∧ p 154 < p 87) ∨
     (p 88 < p 154 ∧ p 154 < p 89) ∨ (p 90 < p 154 ∧ p 154 < p 91) ∨ (p 92 < p 154 ∧ p 154 < p 93)))
 (ℎ245 : ((p 84 < p 158 ∧ p 158 < p 85) ∨ (p 92 < p 158 ∧ p 158 < p 93)))
 (ℎ246 : ((p 84 < p 170 ∧ p 170 < p 85) ∨ (p 92 < p 170 ∧ p 170 < p 93)))
 (ℎ247 : ((p 84 < p 174 ∧ p 174 < p 85) ∨ (p 86 < p 174 ∧ p 174 < p 87) ∨
     (p 88 < p 174 ∧ p 174 < p 89) ∨ (p 90 < p 174 ∧ p 174 < p 91) ∨ (p 92 < p 174 ∧ p 174 < p 93)))
 (ℎ248 : ((p 84 < p 178 ∧ p 178 < p 85) ∨ (p 92 < p 178 ∧ p 178 < p 93)))
: False := by
  have ℎ249 : (p 174 < p 89 ∨ ¬((p 174 ≤ p 90 ∨ p 91 ≤ p 174)) ∨ ¬((p 174 ≤ p 92 ∨ p 93 ≤ p 174)) ∨
      ¬((p 174 ≤ p 84 ∨ p 85 ≤ p 174))) := by
    clear * - ℎ167 ℎ168 ℎ169 ℎ170 ℎ247
    grind (splits := 10000) (ematch := 0) only
  have ℎ250 : (p 148 < p 44 ∨ p 47 < p 148 ∨ p 148 < p 38 ∨ ¬((p 148 ≤ p 45 ∨ p 46 ≤ p 148))) := by
    clear * - ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ210
    grind (splits := 10000) (ematch := 0) only
  have ℎ251 : (p 148 < p 46 ∨ p 148 < p 38 ∨ p 47 < p 148) := by
    clear * - ℎ83 ℎ84 ℎ85 ℎ86 ℎ250
    grind (splits := 10000) (ematch := 0) only
  have ℎ252 : (p 148 < p 46 ∨ p 47 < p 148) := by
    clear * - ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ251
    grind (splits := 10000) (ematch := 0) only
  have ℎ253 : (p 47 ≤ p 161 ∨ p 75 ≤ p 181 ∨ p 181 ≤ p 56 ∨ p 148 ≤ p 47) := by
    clear * - ℎ105 ℎ143
    grind (splits := 10000) (ematch := 0) only
  have ℎ254 : (p 148 ≤ p 47 ∨ p 75 ≤ p 181 ∨ p 181 ≤ p 56) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ87 ℎ88 ℎ105 ℎ143 ℎ214 ℎ253
    grind (splits := 10000) (ematch := 0) only
  have ℎ255 : p 181 < p 75 := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ141 ℎ142 ℎ235
    grind (splits := 10000) (ematch := 0) only
  have ℎ256 : p 158 < p 93 := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ245
    grind (splits := 10000) (ematch := 0) only
  have ℎ257 : (p 85 ≤ p 150 ∨ p 150 ≤ p 92) := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176
    grind (splits := 10000) (ematch := 0) only
  have ℎ258 : p 84 < p 150 := by
    clear * - ℎ161 ℎ162 ℎ243 ℎ257
    grind (splits := 10000) (ematch := 0) only
  have ℎ259 : (p 150 ≤ p 84 ∨ p 179 ≤ p 48 ∨ p 48 ≤ p 155) := by
    clear * - ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ160
    grind (splits := 10000) (ematch := 0) only
  have ℎ260 : p 48 ≤ p 155 := by
    clear * - ℎ90 ℎ91 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ108 ℎ109 ℎ110
      ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ160 ℎ221 ℎ258 ℎ259
    grind (splits := 10000) (ematch := 0) only
  have ℎ261 : (p 51 < p 155 ∨ p 57 < p 155) := by
    clear * - ℎ96 ℎ97 ℎ98 ℎ99 ℎ220 ℎ260
    grind (splits := 10000) (ematch := 0) only
  have ℎ262 : (p 155 ≤ p 57 ∨ p 57 ≤ p 181) := by
    clear * - ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ179 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ263 : p 181 < p 57 := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ224
    grind (splits := 10000) (ematch := 0) only
  have ℎ264 : p 66 < p 179 := by
    clear * - ℎ125 ℎ126 ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ232
    grind (splits := 10000) (ematch := 0) only
  have ℎ265 : (p 143 ≤ p 91 ∨ p 91 ≤ p 154 ∨ p 153 ≤ p 51) := by
    clear * - ℎ95 ℎ114 ℎ115
    grind (splits := 10000) (ematch := 0) only
  have ℎ266 : (p 45 < p 142 ∨ p 47 < p 142 ∨ p 142 < p 38 ∨ p 90 ≤ p 143 ∨ p 39 ≤ p 175 ∨
      p 174 ≤ p 90) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ93 ℎ94 ℎ152 ℎ153 ℎ209
    grind (splits := 10000) (ematch := 0) only
  have ℎ267 : (p 90 ≤ p 143 ∨ p 142 < p 38 ∨ p 47 < p 142 ∨ p 39 ≤ p 175 ∨ p 174 ≤ p 90) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ93 ℎ94 ℎ152 ℎ153 ℎ266
    grind (splits := 10000) (ematch := 0) only
  have ℎ268 : (p 174 ≤ p 90 ∨ p 1 ≤ p 155 ∨ p 113 ≤ p 1 ∨ p 153 ≤ p 51 ∨ p 93 < p 143 ∨
      p 143 < p 84 ∨ ¬((p 143 ≤ p 85 ∨ p 86 ≤ p 143)) ∨ ¬((p 143 ≤ p 87 ∨ p 88 ≤ p 143)) ∨
      p 47 < p 142 ∨ p 39 ≤ p 175 ∨ p 142 < p 38 ∨ p 114 < p 84 ∨ ¬((p 114 ≤ p 85 ∨ p 86 ≤ p 114)) ∨
      ¬((p 114 ≤ p 87 ∨ p 88 ≤ p 114)) ∨ p 93 < p 114 ∨ p 11 ≤ p 175 ∨ p 113 ≤ p 11) := by
    clear * - ℎ39 ℎ40 ℎ116 ℎ117 ℎ152 ℎ153 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173
      ℎ174 ℎ236 ℎ238 ℎ244 ℎ265 ℎ267
    grind (splits := 10000) (ematch := 0) only
  have ℎ269 : (p 89 ≤ p 174 ∨ p 173 ≤ p 69 ∨ p 67 ≤ p 186) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ150 ℎ151 ℎ171
    grind (splits := 10000) (ematch := 0) only
  have ℎ270 : (p 85 ≤ p 174 ∨ p 67 ≤ p 184 ∨ p 173 ≤ p 69) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ150 ℎ151 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167
    grind (splits := 10000) (ematch := 0) only
  have ℎ271 : (p 67 ≤ p 186 ∨ p 173 ≤ p 69 ∨ ¬((p 174 ≤ p 90 ∨ p 91 ≤ p 174)) ∨ ¬((p 174 ≤ p 92 ∨
      p 93 ≤ p 174))) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ150 ℎ151 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ247 ℎ269 ℎ270
    grind (splits := 10000) (ematch := 0) only
  have ℎ272 : (p 90 < p 174 ∨ p 173 ≤ p 69 ∨ p 67 ≤ p 186) := by
    clear * - ℎ173 ℎ174 ℎ175 ℎ176 ℎ271
    grind (splits := 10000) (ematch := 0) only
  have ℎ273 : (p 186 ≤ p 74 ∨ p 105 < p 66 ∨ p 75 < p 105 ∨ ¬((p 105 ≤ p 67 ∨ p 68 ≤ p 105)) ∨
      p 104 ≤ p 1 ∨ p 1 ≤ p 155 ∨ p 153 ≤ p 51 ∨ p 49 ≤ p 186) := by
    clear * - ℎ21 ℎ22 ℎ92 ℎ93 ℎ94 ℎ95 ℎ114 ℎ115 ℎ116 ℎ117 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140
      ℎ225
    grind (splits := 10000) (ematch := 0) only
  have ℎ274 : (p 113 ≤ p 9 ∨ p 4 ≤ p 124 ∨ p 124 ≤ p 23) := by
    clear * - ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ16 ℎ17 ℎ39 ℎ40 ℎ41
    grind (splits := 10000) (ematch := 0) only
  have ℎ275 : (p 10 ≤ p 113 ∨ p 21 ≤ p 179 ∨ p 159 ≤ p 10 ∨ p 179 ≤ p 66) := by
    clear * - ℎ38 ℎ124
    grind (splits := 10000) (ematch := 0) only
  have ℎ276 : (p 179 ≤ p 20 ∨ p 121 ≤ p 92 ∨ p 20 ≤ p 124) := by
    clear * - ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171
      ℎ172 ℎ173 ℎ174 ℎ175 ℎ176
    grind (splits := 10000) (ematch := 0) only
  have ℎ277 : (p 20 ≤ p 124 ∨ p 179 ≤ p 20) := by
    clear * - ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ160 ℎ240 ℎ276
    grind (splits := 10000) (ematch := 0) only
  have ℎ278 : p 129 < p 93 := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ242
    grind (splits := 10000) (ematch := 0) only
  have ℎ279 : (p 124 ≤ p 23 ∨ p 21 ≤ p 181) := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ179 ℎ278
    grind (splits := 10000) (ematch := 0) only
  have ℎ280 : (p 124 ≤ p 25 ∨ p 21 ≤ p 181) := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ179 ℎ278
    grind (splits := 10000) (ematch := 0) only
  have ℎ281 : p 21 ≤ p 181 := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ52 ℎ53 ℎ160 ℎ161 ℎ162 ℎ163
      ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ179 ℎ201 ℎ203 ℎ277
      ℎ279 ℎ280
    grind (splits := 10000) (ematch := 0) only
  have ℎ282 : (p 115 ≤ p 13 ∨ p 105 ≤ p 75) := by
    clear * - ℎ23 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ206 ℎ255 ℎ281
    grind (splits := 10000) (ematch := 0) only
  have ℎ283 : p 20 < p 179 := by
    clear * - ℎ36 ℎ37 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ203
    grind (splits := 10000) (ematch := 0) only
  have ℎ284 : (p 179 ≤ p 28 ∨ p 29 < p 124 ∨ p 121 ≤ p 84) := by
    clear * - ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ160 ℎ201 ℎ277 ℎ283
    grind (splits := 10000) (ematch := 0) only
  have ℎ285 : (p 85 ≤ p 121 ∨ p 121 ≤ p 92) := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176
    grind (splits := 10000) (ematch := 0) only
  have ℎ286 : p 84 < p 121 := by
    clear * - ℎ161 ℎ162 ℎ240 ℎ285
    grind (splits := 10000) (ematch := 0) only
  have ℎ287 : (p 29 ≤ p 181 ∨ p 93 ≤ p 129 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93 ∨ p 124 ≤ p 29) := by
    clear * - ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ103 ℎ104 ℎ105
    grind (splits := 10000) (ematch := 0) only
  have ℎ288 : (p 124 ≤ p 29 ∨ p 93 ≤ p 129 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93) := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ52 ℎ53 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64
      ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ103 ℎ104 ℎ105 ℎ206 ℎ287
    grind (splits := 10000) (ematch := 0) only
  have ℎ289 : (p 11 ≤ p 173 ∨ p 173 ≤ p 18) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33
    grind (splits := 10000) (ematch := 0) only
  have ℎ290 : (p 14 ≤ p 119 ∨ p 119 < p 16) := by
    clear * - ℎ26 ℎ27 ℎ28 ℎ29
    grind (splits := 10000) (ematch := 0) only
  have ℎ291 : (p 16 ≤ p 119 ∨ p 119 < p 18) := by
    clear * - ℎ30 ℎ31 ℎ32 ℎ33
    grind (splits := 10000) (ematch := 0) only
  have ℎ292 : (p 119 ≤ p 19 ∨ p 19 ≤ p 161) := by
    clear * - ℎ51 ℎ143 ℎ206 ℎ255 ℎ281
    grind (splits := 10000) (ematch := 0) only
  have ℎ293 : (p 113 < p 14 ∨ ¬((p 113 ≤ p 17 ∨ p 18 ≤ p 113)) ∨ ¬((p 113 ≤ p 15 ∨ p 16 ≤ p 113)) ∨
      p 19 < p 113) := by
    clear * - ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ191
    grind (splits := 10000) (ematch := 0) only
  have ℎ294 : (p 10 ≤ p 119 ∨ p 21 ≤ p 184) := by
    clear * - ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ34 ℎ35 ℎ38 ℎ39 ℎ40
      ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ124 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ195 ℎ264
      ℎ293
    grind (splits := 10000) (ematch := 0) only
  have ℎ295 : (p 159 ≤ p 38 ∨ p 0 ≤ p 113 ∨ p 179 ≤ p 66 ∨ p 21 ≤ p 179 ∨ p 130 ≤ p 0) := by
    clear * - ℎ38 ℎ70 ℎ124
    grind (splits := 10000) (ematch := 0) only
  have ℎ296 : (p 179 ≤ p 66 ∨ p 21 ≤ p 179 ∨ p 130 ≤ p 0 ∨ p 0 ≤ p 113) := by
    clear * - ℎ38 ℎ70 ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ124 ℎ211 ℎ295
    grind (splits := 10000) (ematch := 0) only
  have ℎ297 : p 0 < p 130 := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ185
    grind (splits := 10000) (ematch := 0) only
  have ℎ298 : p 181 < p 29 := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ52 ℎ53 ℎ206
    grind (splits := 10000) (ematch := 0) only
  have ℎ299 : (p 124 ≤ p 23 ∨ p 9 < p 124 ∨ p 20 ≤ p 101) := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ36 ℎ37 ℎ38 ℎ39 ℎ40 ℎ41 ℎ184
    grind (splits := 10000) (ematch := 0) only
  have ℎ300 : p 161 < p 47 := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ87 ℎ88 ℎ214
    grind (splits := 10000) (ematch := 0) only
  have ℎ301 : (p 124 ≤ p 9 ∨ p 9 ≤ p 132 ∨ p 147 ≤ p 93 ∨ p 75 ≤ p 181 ∨ p 181 ≤ p 56) := by
    clear * - ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ89 ℎ103 ℎ104 ℎ105 ℎ143 ℎ278 ℎ300
    grind (splits := 10000) (ematch := 0) only
  have ℎ302 : p 132 < p 9 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ16 ℎ17 ℎ186
    grind (splits := 10000) (ematch := 0) only
  have ℎ303 : (p 23 < p 124 ∨ p 29 < p 124) := by
    clear * - ℎ42 ℎ43 ℎ44 ℎ45 ℎ201 ℎ277 ℎ283
    grind (splits := 10000) (ematch := 0) only
  have ℎ304 : (p 186 ≤ p 56 ∨ p 147 ≤ p 93) := by
    clear * - ℎ103 ℎ104 ℎ105 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178
    grind (splits := 10000) (ematch := 0) only
  have ℎ305 : (p 119 < p 18 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93 ∨ ¬((p 113 ≤ p 3 ∨ p 4 ≤ p 113)) ∨
      ¬((p 113 ≤ p 7 ∨ p 8 ≤ p 113)) ∨ ¬((p 113 ≤ p 5 ∨ p 6 ≤ p 113)) ∨ p 101 ≤ p 19) := by
    clear * - ℎ15 ℎ16 ℎ17 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42
      ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ92 ℎ93 ℎ94 ℎ95 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ118 ℎ119 ℎ120
      ℎ121 ℎ122 ℎ123 ℎ143 ℎ168 ℎ169 ℎ170 ℎ171 ℎ182 ℎ188 ℎ194 ℎ196 ℎ200 ℎ203 ℎ204 ℎ206 ℎ223 ℎ255 ℎ256
      ℎ261 ℎ264 ℎ278 ℎ281 ℎ284 ℎ286 ℎ288 ℎ290 ℎ291 ℎ292 ℎ294 ℎ296 ℎ297 ℎ298 ℎ299 ℎ301 ℎ302 ℎ303 ℎ304
    grind (splits := 10000) (ematch := 0) only
  have ℎ306 : (p 113 ≤ p 17 ∨ p 19 < p 115 ∨ p 115 < p 10) := by
    clear * - ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ39 ℎ40 ℎ41 ℎ42 ℎ192
    grind (splits := 10000) (ematch := 0) only
  have ℎ307 : (p 96 ≤ p 39 ∨ p 19 < p 115 ∨ p 113 ≤ p 3 ∨ p 175 ≤ p 18 ∨ p 39 ≤ p 175) := by
    clear * - ℎ5 ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42
      ℎ306
    grind (splits := 10000) (ematch := 0) only
  have ℎ308 : (p 39 < p 96 ∨ p 96 < p 38) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ87 ℎ88 ℎ207
    grind (splits := 10000) (ematch := 0) only
  have ℎ309 : (p 96 ≤ p 41 ∨ p 113 ≤ p 3 ∨ p 39 ≤ p 175 ∨ p 175 ≤ p 18 ∨ p 18 ≤ p 119) := by
    clear * - ℎ5 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ73 ℎ74 ℎ75 ℎ76
    grind (splits := 10000) (ematch := 0) only
  have ℎ310 : (p 18 ≤ p 119 ∨ p 113 ≤ p 3 ∨ p 39 ≤ p 175 ∨ p 175 ≤ p 18 ∨ p 96 < p 38) := by
    clear * - ℎ5 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85
      ℎ86 ℎ87 ℎ88 ℎ207 ℎ309
    grind (splits := 10000) (ematch := 0) only
  have ℎ311 : (p 113 ≤ p 3 ∨ p 175 ≤ p 18 ∨ p 39 ≤ p 175 ∨ p 96 < p 38) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49
      ℎ50 ℎ51 ℎ143 ℎ196 ℎ206 ℎ255 ℎ281 ℎ307 ℎ308 ℎ310
    grind (splits := 10000) (ematch := 0) only
  have ℎ312 : (p 178 < p 93 ∨ p 155 ≤ p 51 ∨ p 49 ≤ p 186) := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170
      ℎ171 ℎ248 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ313 : (p 175 ≤ p 46 ∨ p 47 < p 148 ∨ p 147 ≤ p 93) := by
    clear * - ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ103 ℎ104 ℎ105 ℎ106
      ℎ107 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ223 ℎ250 ℎ256 ℎ261 ℎ304 ℎ312
    grind (splits := 10000) (ematch := 0) only
  have ℎ314 : (p 100 ≤ p 43 ∨ p 39 < p 100) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80
    grind (splits := 10000) (ematch := 0) only
  have ℎ315 : (p 100 ≤ p 41 ∨ p 39 < p 100) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76
    grind (splits := 10000) (ematch := 0) only
  have ℎ316 : (p 39 < p 100 ∨ p 100 < p 38) := by
    clear * - ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ87 ℎ88 ℎ208 ℎ314 ℎ315
    grind (splits := 10000) (ematch := 0) only
  have ℎ317 : (p 38 ≤ p 100 ∨ p 159 ≤ p 38 ∨ p 9 < p 124) := by
    clear * - ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ70 ℎ124 ℎ160 ℎ184 ℎ264 ℎ286 ℎ297
    grind (splits := 10000) (ematch := 0) only
  have ℎ318 : p 84 < p 170 := by
    clear * - ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ246
    grind (splits := 10000) (ematch := 0) only
  have ℎ319 : (p 101 ≤ p 19 ∨ p 147 ≤ p 93 ∨ p 153 ≤ p 8 ∨ p 19 ≤ p 161 ∨ p 181 ≤ p 56) := by
    clear * - ℎ15 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ143 ℎ255 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ320 : (p 10 ≤ p 101 ∨ p 101 ≤ p 11) := by
    clear * - ℎ18 ℎ19
    grind (splits := 10000) (ematch := 0) only
  have ℎ321 : (p 100 ≤ p 39 ∨ p 19 < p 101 ∨ p 175 ≤ p 18 ∨ p 39 ≤ p 175) := by
    clear * - ℎ13 ℎ14 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ190 ℎ320
    grind (splits := 10000) (ematch := 0) only
  have ℎ322 : (p 153 ≤ p 8 ∨ p 147 ≤ p 93 ∨ p 181 ≤ p 56 ∨ p 175 ≤ p 18) := by
    clear * - ℎ13 ℎ14 ℎ15 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ73 ℎ74 ℎ75 ℎ76
      ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121
      ℎ122 ℎ123 ℎ124 ℎ143 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ196 ℎ211 ℎ216 ℎ254
      ℎ255 ℎ256 ℎ264 ℎ301 ℎ302 ℎ313 ℎ316 ℎ317 ℎ318 ℎ319 ℎ321
    grind (splits := 10000) (ematch := 0) only
  have ℎ323 : (p 126 < p 26 ∨ p 29 < p 126) := by
    clear * - ℎ44 ℎ45 ℎ46 ℎ47 ℎ60 ℎ61 ℎ62 ℎ63 ℎ202 ℎ277 ℎ283
    grind (splits := 10000) (ematch := 0) only
  have ℎ324 : (p 126 ≤ p 29 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93) := by
    clear * - ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ103 ℎ104 ℎ105 ℎ278 ℎ298
    grind (splits := 10000) (ematch := 0) only
  have ℎ325 : (p 175 ≤ p 18 ∨ p 147 ≤ p 93 ∨ p 181 ≤ p 56) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ48 ℎ49 ℎ50 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61
      ℎ62 ℎ63 ℎ70 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112
      ℎ113 ℎ124 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ184 ℎ187 ℎ211 ℎ216 ℎ254 ℎ255
      ℎ258 ℎ264 ℎ286 ℎ297 ℎ301 ℎ302 ℎ305 ℎ308 ℎ311 ℎ313 ℎ316 ℎ317 ℎ318 ℎ321 ℎ322 ℎ323 ℎ324
    grind (splits := 10000) (ematch := 0) only
  have ℎ326 : (p 105 ≤ p 75 ∨ p 1 ≤ p 155 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33
      ℎ34 ℎ35 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66
      ℎ67 ℎ68 ℎ69 ℎ92 ℎ93 ℎ94 ℎ95 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ150
      ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169
      ℎ170 ℎ171 ℎ182 ℎ192 ℎ195 ℎ197 ℎ198 ℎ203 ℎ204 ℎ206 ℎ223 ℎ255 ℎ256 ℎ261 ℎ264 ℎ274 ℎ275 ℎ278 ℎ281
      ℎ282 ℎ284 ℎ286 ℎ288 ℎ289 ℎ296 ℎ297 ℎ303 ℎ304 ℎ312 ℎ323 ℎ324 ℎ325
    grind (splits := 10000) (ematch := 0) only
  have ℎ327 : (p 170 ≤ p 84 ∨ p 66 ≤ p 105 ∨ p 11 ≤ p 173) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ160 ℎ264
    grind (splits := 10000) (ematch := 0) only
  have ℎ328 : (p 69 < p 173 ∨ p 75 < p 173) := by
    clear * - ℎ131 ℎ132 ℎ133 ℎ134 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ160 ℎ227 ℎ264 ℎ318
    grind (splits := 10000) (ematch := 0) only
  have ℎ329 : (p 1 < p 104 ∨ p 104 < p 0) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ16 ℎ17 ℎ180
    grind (splits := 10000) (ematch := 0) only
  have ℎ330 : (p 51 < p 153 ∨ p 153 < p 48 ∨ p 57 < p 153) := by
    clear * - ℎ96 ℎ97 ℎ98 ℎ99 ℎ219
    grind (splits := 10000) (ematch := 0) only
  have ℎ331 : (p 48 ≤ p 153 ∨ p 179 ≤ p 48) := by
    clear * - ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ160 ℎ258
    grind (splits := 10000) (ematch := 0) only
  have ℎ332 : (p 90 ≤ p 147 ∨ p 147 ≤ p 93) := by
    clear * - ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178
    grind (splits := 10000) (ematch := 0) only
  have ℎ333 : (p 1 < p 113 ∨ p 113 < p 0) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ16 ℎ17 ℎ182
    grind (splits := 10000) (ematch := 0) only
  have ℎ334 : (p 1 ≤ p 155 ∨ p 181 ≤ p 56 ∨ p 147 ≤ p 93) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ34 ℎ35 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42
      ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ70 ℎ73 ℎ74 ℎ75
      ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ92 ℎ93 ℎ94 ℎ95 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115
      ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ129 ℎ130 ℎ143 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150
      ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169
      ℎ170 ℎ171 ℎ172 ℎ179 ℎ191 ℎ195 ℎ198 ℎ203 ℎ204 ℎ211 ℎ216 ℎ221 ℎ223 ℎ234 ℎ254 ℎ255 ℎ256 ℎ261 ℎ264
      ℎ268 ℎ272 ℎ273 ℎ275 ℎ278 ℎ284 ℎ286 ℎ288 ℎ296 ℎ297 ℎ300 ℎ303 ℎ304 ℎ312 ℎ313 ℎ318 ℎ325 ℎ326 ℎ327
      ℎ328 ℎ329 ℎ330 ℎ331 ℎ332 ℎ333
    grind (splits := 10000) (ematch := 0) only
  have ℎ335 : p 124 ≤ p 29 := by
    clear * - ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ179 ℎ278 ℎ298
    grind (splits := 10000) (ematch := 0) only
  have ℎ336 : (p 113 ≤ p 17 ∨ p 19 < p 115) := by
    clear * - ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ39 ℎ40 ℎ41 ℎ42 ℎ306
    grind (splits := 10000) (ematch := 0) only
  have ℎ337 : p 161 < p 19 := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ34 ℎ35 ℎ196
    grind (splits := 10000) (ematch := 0) only
  have ℎ338 : (p 110 < p 4 ∨ p 9 < p 110 ∨ p 110 < p 8) := by
    clear * - ℎ0 ℎ1 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ32 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50
      ℎ51 ℎ143 ℎ181 ℎ203 ℎ206 ℎ255 ℎ264 ℎ281 ℎ284 ℎ286 ℎ296 ℎ297 ℎ333 ℎ335 ℎ336 ℎ337
    grind (splits := 10000) (ematch := 0) only
  have ℎ339 : (p 110 < p 8 ∨ p 9 < p 110) := by
    clear * - ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ338
    grind (splits := 10000) (ematch := 0) only
  have ℎ340 : (p 11 ≤ p 161 ∨ p 75 < p 105) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ143
    grind (splits := 10000) (ematch := 0) only
  have ℎ341 : (p 13 < p 115 ∨ p 115 < p 10 ∨ p 19 < p 115) := by
    clear * - ℎ24 ℎ25 ℎ26 ℎ27 ℎ192
    grind (splits := 10000) (ematch := 0) only
  have ℎ342 : (p 66 ≤ p 109 ∨ p 16 ≤ p 117) := by
    clear * - ℎ30 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ203 ℎ264 ℎ284 ℎ286 ℎ335
    grind (splits := 10000) (ematch := 0) only
  have ℎ343 : (p 109 ≤ p 75 ∨ p 119 ≤ p 17) := by
    clear * - ℎ31 ℎ51 ℎ206 ℎ255 ℎ281
    grind (splits := 10000) (ematch := 0) only
  have ℎ344 : (p 11 ≤ p 161 ∨ p 75 < p 109) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ143
    grind (splits := 10000) (ematch := 0) only
  have ℎ345 : p 117 ≤ p 19 := by
    clear * - ℎ32 ℎ33 ℎ34 ℎ35 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ143 ℎ196 ℎ206 ℎ255 ℎ281 ℎ343 ℎ344
    grind (splits := 10000) (ematch := 0) only
  have ℎ346 : (p 117 < p 16 ∨ p 117 < p 10) := by
    clear * - ℎ26 ℎ27 ℎ28 ℎ29 ℎ193 ℎ345
    grind (splits := 10000) (ematch := 0) only
  have ℎ347 : p 117 < p 16 := by
    clear * - ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ346
    grind (splits := 10000) (ematch := 0) only
  have ℎ348 : (p 72 < p 143 ∨ ¬((p 143 ≤ p 66 ∨ p 67 ≤ p 143)) ∨ ¬((p 143 ≤ p 70 ∨ p 71 ≤ p 143)) ∨
      ¬((p 143 ≤ p 68 ∨ p 69 ≤ p 143))) := by
    clear * - ℎ137 ℎ138 ℎ139 ℎ140 ℎ230
    grind (splits := 10000) (ematch := 0) only
  have ℎ349 : p 178 < p 93 := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ248
    grind (splits := 10000) (ematch := 0) only
  have ℎ350 : (p 142 < p 40 ∨ p 39 < p 142) := by
    clear * - ℎ73 ℎ74
    grind (splits := 10000) (ematch := 0) only
  have ℎ351 : (p 39 < p 142 ∨ p 142 < p 38) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ87 ℎ88 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98
      ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ179 ℎ209 ℎ224 ℎ252 ℎ254 ℎ255 ℎ256
      ℎ261 ℎ262 ℎ263 ℎ350
    grind (splits := 10000) (ematch := 0) only
  have ℎ352 : (p 124 < p 6 ∨ p 9 < p 124) := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ184
    grind (splits := 10000) (ematch := 0) only
  have ℎ353 : p 126 ≤ p 29 := by
    clear * - ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ179 ℎ278 ℎ298
    grind (splits := 10000) (ematch := 0) only
  have ℎ354 : (p 11 < p 113 ∨ p 113 < p 10 ∨ ¬((p 113 ≤ p 17 ∨ p 18 ≤ p 113)) ∨ ¬((p 113 ≤ p 15 ∨
      p 16 ≤ p 113))) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ34 ℎ35 ℎ191
    grind (splits := 10000) (ematch := 0) only
  have ℎ355 : (p 11 < p 113 ∨ p 113 < p 10) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ143 ℎ206 ℎ255
      ℎ281 ℎ336 ℎ337 ℎ354
    grind (splits := 10000) (ematch := 0) only
  have ℎ356 : (p 11 ≤ p 175 ∨ p 46 ≤ p 100 ∨ p 175 ≤ p 46) := by
    clear * - ℎ12 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ48 ℎ49 ℎ50
      ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ124 ℎ143 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ195
      ℎ203 ℎ206 ℎ255 ℎ264 ℎ275 ℎ281 ℎ284 ℎ286 ℎ300 ℎ302 ℎ303 ℎ318 ℎ323 ℎ335 ℎ352 ℎ353 ℎ355
    grind (splits := 10000) (ematch := 0) only
  have ℎ357 : (p 38 ≤ p 100 ∨ p 100 ≤ p 43) := by
    clear * - ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80
    grind (splits := 10000) (ematch := 0) only
  have ℎ358 : (p 100 < p 46 ∨ p 47 < p 100) := by
    clear * - ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ208 ℎ357
    grind (splits := 10000) (ematch := 0) only
  have ℎ359 : p 119 ≤ p 9 := by
    clear * - ℎ51 ℎ89 ℎ143 ℎ206 ℎ255 ℎ281 ℎ300 ℎ302
    grind (splits := 10000) (ematch := 0) only
  have ℎ360 : p 119 < p 8 := by
    clear * - ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49
      ℎ50 ℎ183 ℎ203 ℎ264 ℎ284 ℎ286 ℎ296 ℎ297 ℎ335 ℎ359
    grind (splits := 10000) (ematch := 0) only
  have ℎ361 : p 155 < p 54 := by
    clear * - ℎ98 ℎ99 ℎ100 ℎ101 ℎ220 ℎ260 ℎ262 ℎ263
    grind (splits := 10000) (ematch := 0) only
  have ℎ362 : (p 1 ≤ p 153 ∨ p 143 ≤ p 72 ∨ p 104 ≤ p 1 ∨ p 153 ≤ p 51 ∨ p 72 ≤ p 105) := by
    clear * - ℎ21 ℎ22 ℎ95
    grind (splits := 10000) (ematch := 0) only
  have ℎ363 : (p 26 ≤ p 126 ∨ ¬((p 125 ≤ p 86 ∨ p 87 ≤ p 125)) ∨ ¬((p 125 ≤ p 84 ∨ p 85 ≤ p 125)) ∨
      ¬((p 125 ≤ p 88 ∨ p 89 ≤ p 125)) ∨ p 90 ≤ p 118) := by
    clear * - ℎ48 ℎ62 ℎ63 ℎ173 ℎ174 ℎ175 ℎ176 ℎ241
    grind (splits := 10000) (ematch := 0) only
  have ℎ364 : (p 87 < p 118 ∨ p 93 < p 118 ∨ p 114 < p 84) := by
    clear * - ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60
      ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ204 ℎ236 ℎ237
      ℎ278 ℎ286 ℎ303 ℎ323 ℎ335 ℎ353 ℎ363
    grind (splits := 10000) (ematch := 0) only
  have ℎ365 : (p 11 ≤ p 173 ∨ p 113 ≤ p 11 ∨ p 84 ≤ p 114) := by
    clear * - ℎ39 ℎ40 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ318
    grind (splits := 10000) (ematch := 0) only
  have ℎ366 : p 175 < p 72 := by
    clear * - ℎ133 ℎ134 ℎ135 ℎ136 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156
      ℎ157 ℎ158 ℎ159 ℎ160 ℎ179 ℎ228 ℎ255 ℎ264 ℎ318 ℎ349
    grind (splits := 10000) (ematch := 0) only
  have ℎ367 : (p 109 ≤ p 67 ∨ p 184 ≤ p 56 ∨ p 54 ≤ p 155 ∨ p 153 ≤ p 8 ∨ p 8 ≤ p 110 ∨
      ¬((p 174 ≤ p 84 ∨ p 85 ≤ p 174)) ∨ ¬((p 174 ≤ p 86 ∨ p 87 ≤ p 174))) := by
    clear * - ℎ31 ℎ32 ℎ102 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ137 ℎ138 ℎ139 ℎ140 ℎ152 ℎ153 ℎ168
      ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ233 ℎ234 ℎ247 ℎ366
    grind (splits := 10000) (ematch := 0) only
  have ℎ368 : (p 85 < p 118 ∨ p 93 < p 118 ∨ ¬((p 118 ≤ p 89 ∨ p 90 ≤ p 118)) ∨ p 118 < p 84 ∨
      ¬((p 118 ≤ p 91 ∨ p 92 ≤ p 118))) := by
    clear * - ℎ163 ℎ164 ℎ165 ℎ166 ℎ237
    grind (splits := 10000) (ematch := 0) only
  have ℎ369 : (p 101 ≤ p 17 ∨ p 153 ≤ p 8 ∨ p 147 ≤ p 93 ∨ p 109 ≤ p 75) := by
    clear * - ℎ15 ℎ31 ℎ92 ℎ93 ℎ94 ℎ95 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122
      ℎ123 ℎ179 ℎ224 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263
    grind (splits := 10000) (ematch := 0) only
  have ℎ370 : (p 90 ≤ p 147 ∨ p 154 ≤ p 90 ∨ p 54 ≤ p 155) := by
    clear * - ℎ102 ℎ116 ℎ117
    grind (splits := 10000) (ematch := 0) only
  have ℎ371 : (p 91 ≤ p 154 ∨ p 154 ≤ p 92) := by
    clear * - ℎ175 ℎ176
    grind (splits := 10000) (ematch := 0) only
  have ℎ372 : (p 154 ≤ p 92 ∨ p 54 ≤ p 155 ∨ p 93 < p 147 ∨ p 147 < p 84 ∨ ¬((p 147 ≤ p 85 ∨
      p 86 ≤ p 147)) ∨ ¬((p 147 ≤ p 87 ∨ p 88 ≤ p 147))) := by
    clear * - ℎ102 ℎ116 ℎ117 ℎ173 ℎ174 ℎ239 ℎ370 ℎ371
    grind (splits := 10000) (ematch := 0) only
  have ℎ373 : (p 118 ≤ p 91 ∨ p 153 ≤ p 8 ∨ p 91 ≤ p 154 ∨ p 8 ≤ p 119) := by
    clear * - ℎ49 ℎ50 ℎ114 ℎ115
    grind (splits := 10000) (ematch := 0) only
  have ℎ374 : (p 186 ≤ p 28 ∨ p 29 < p 101 ∨ ¬((p 101 ≤ p 23 ∨ p 24 ≤ p 101)) ∨ p 100 ≤ p 49 ∨
      p 49 ≤ p 186) := by
    clear * - ℎ12 ℎ13 ℎ14 ℎ40 ℎ41 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ143 ℎ200 ℎ206 ℎ255 ℎ281 ℎ299
      ℎ300 ℎ302 ℎ303 ℎ323 ℎ335 ℎ352 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ375 : (p 186 ≤ p 56 ∨ ¬((p 154 ≤ p 86 ∨ p 87 ≤ p 154)) ∨ ¬((p 154 ≤ p 88 ∨ p 89 ≤ p 154)) ∨
      ¬((p 154 ≤ p 84 ∨ p 85 ≤ p 154)) ∨ p 54 ≤ p 155) := by
    clear * - ℎ102 ℎ103 ℎ104 ℎ105 ℎ116 ℎ117 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ244
    grind (splits := 10000) (ematch := 0) only
  have ℎ376 : (p 8 ≤ p 119 ∨ p 118 ≤ p 93 ∨ p 153 ≤ p 8) := by
    clear * - ℎ49 ℎ50 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ377 : (p 153 ≤ p 8 ∨ p 118 ≤ p 93) := by
    clear * - ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49
      ℎ50 ℎ51 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166
      ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ183 ℎ203 ℎ256 ℎ264 ℎ296 ℎ297 ℎ359
      ℎ376
    grind (splits := 10000) (ematch := 0) only
  have ℎ378 : (p 89 ≤ p 154 ∨ p 153 ≤ p 8 ∨ p 8 ≤ p 119 ∨ ¬((p 118 ≤ p 85 ∨ p 86 ≤ p 118)) ∨
      ¬((p 118 ≤ p 87 ∨ p 88 ≤ p 118))) := by
    clear * - ℎ48 ℎ49 ℎ50 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ114 ℎ115 ℎ171 ℎ172 ℎ173 ℎ174 ℎ237
      ℎ286 ℎ323 ℎ353 ℎ373 ℎ377
    grind (splits := 10000) (ematch := 0) only
  have ℎ379 : (p 88 ≤ p 118 ∨ ¬((p 125 ≤ p 86 ∨ p 87 ≤ p 125)) ∨ ¬((p 125 ≤ p 84 ∨
      p 85 ≤ p 125))) := by
    clear * - ℎ48 ℎ62 ℎ63 ℎ169 ℎ170 ℎ171 ℎ172 ℎ323 ℎ353 ℎ363
    grind (splits := 10000) (ematch := 0) only
  have ℎ380 : (p 101 < p 16 ∨ p 24 ≤ p 101 ∨ p 19 < p 101) := by
    clear * - ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ44 ℎ45 ℎ46 ℎ190 ℎ320 ℎ346
    grind (splits := 10000) (ematch := 0) only
  have ℎ381 : (p 109 < p 74 ∨ p 75 < p 109 ∨ p 109 < p 66 ∨ ¬((p 109 ≤ p 67 ∨ p 68 ≤ p 109))) := by
    clear * - ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ226
    grind (splits := 10000) (ematch := 0) only
  have ℎ382 : (p 109 < p 74 ∨ p 109 < p 66 ∨ p 75 < p 109) := by
    clear * - ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ381
    grind (splits := 10000) (ematch := 0) only
  have ℎ383 : (p 101 ≤ p 17 ∨ p 16 ≤ p 119 ∨ p 24 ≤ p 101) := by
    clear * - ℎ30 ℎ31 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50
    grind (splits := 10000) (ematch := 0) only
  have ℎ384 : (p 12 ≤ p 119 ∨ p 119 < p 14) := by
    clear * - ℎ22 ℎ23 ℎ24 ℎ25
    grind (splits := 10000) (ematch := 0) only
  have ℎ385 : (p 119 < p 16 ∨ ¬((p 119 ≤ p 17 ∨ p 18 ≤ p 119)) ∨ p 119 < p 10) := by
    clear * - ℎ194 ℎ290 ℎ292 ℎ337 ℎ384
    grind (splits := 10000) (ematch := 0) only
  have ℎ386 : (p 109 ≤ p 75 ∨ p 155 ≤ p 8 ∨ p 110 < p 0 ∨ p 9 < p 110 ∨ p 24 ≤ p 101 ∨
      p 119 < p 10) := by
    clear * - ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ31 ℎ32 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ179 ℎ181
      ℎ255 ℎ256 ℎ343 ℎ383 ℎ385
    grind (splits := 10000) (ematch := 0) only
  have ℎ387 : (p 66 ≤ p 109 ∨ p 16 ≤ p 101) := by
    clear * - ℎ12 ℎ13 ℎ14 ℎ30 ℎ38 ℎ39 ℎ40 ℎ41 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ143 ℎ203 ℎ206
      ℎ255 ℎ264 ℎ281 ℎ284 ℎ286 ℎ300 ℎ302 ℎ303 ℎ323 ℎ335 ℎ352 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ388 : (p 100 ≤ p 53 ∨ p 49 < p 100) := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99
    grind (splits := 10000) (ematch := 0) only
  have ℎ389 : (p 49 < p 100 ∨ p 100 < p 48 ∨ p 57 < p 100 ∨ ¬((p 100 ≤ p 55 ∨ p 56 ≤ p 100))) := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ218 ℎ388
    grind (splits := 10000) (ematch := 0) only
  have ℎ390 : (p 48 ≤ p 100 ∨ p 179 ≤ p 48) := by
    clear * - ℎ12 ℎ38 ℎ39 ℎ40 ℎ41 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ143 ℎ203 ℎ206 ℎ255 ℎ281 ℎ284
      ℎ286 ℎ300 ℎ302 ℎ303 ℎ323 ℎ335 ℎ352 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ391 : (p 147 < p 90 ∨ p 90 ≤ p 118 ∨ p 24 ≤ p 101 ∨ p 100 ≤ p 49) := by
    clear * - ℎ13 ℎ14 ℎ38 ℎ39 ℎ40 ℎ41 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ103 ℎ104 ℎ105 ℎ163
      ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ204 ℎ205 ℎ222 ℎ223 ℎ303 ℎ323 ℎ335 ℎ353 ℎ363
    grind (splits := 10000) (ematch := 0) only
  have ℎ392 : (p 184 ≤ p 28 ∨ p 24 ≤ p 101 ∨ p 49 ≤ p 186 ∨ p 100 < p 48 ∨ ¬((p 100 ≤ p 55 ∨
      p 56 ≤ p 100))) := by
    clear * - ℎ13 ℎ14 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102
      ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ168 ℎ169 ℎ170 ℎ171 ℎ218
    grind (splits := 10000) (ematch := 0) only
  have ℎ393 : (p 119 < p 18 ∨ p 119 < p 10) := by
    clear * - ℎ291 ℎ385
    grind (splits := 10000) (ematch := 0) only
  have ℎ394 : (p 109 ≤ p 73 ∨ p 67 < p 109) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138
    grind (splits := 10000) (ematch := 0) only
  have ℎ395 : (p 67 < p 109 ∨ p 109 < p 66) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ141 ℎ142 ℎ226
      ℎ394
    grind (splits := 10000) (ematch := 0) only
  have ℎ396 : (p 39 ≤ p 173 ∨ p 16 ≤ p 117 ∨ p 173 ≤ p 18 ∨ p 24 ≤ p 101) := by
    clear * - ℎ13 ℎ14 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61
      ℎ62 ℎ63 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ89 ℎ124 ℎ143 ℎ203 ℎ206 ℎ211
      ℎ255 ℎ264 ℎ281 ℎ284 ℎ286 ℎ300 ℎ302 ℎ316 ℎ317 ℎ323 ℎ335 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ397 : (p 184 ≤ p 56 ∨ p 54 ≤ p 155 ∨ ¬((p 154 ≤ p 92 ∨ p 93 ≤ p 154)) ∨ ¬((p 154 ≤ p 90 ∨
      p 91 ≤ p 154)) ∨ ¬((p 154 ≤ p 84 ∨ p 85 ≤ p 154)) ∨ p 93 < p 147 ∨ p 147 < p 84 ∨
      ¬((p 147 ≤ p 91 ∨ p 92 ≤ p 147)) ∨ ¬((p 147 ≤ p 87 ∨ p 88 ≤ p 147))) := by
    clear * - ℎ102 ℎ103 ℎ104 ℎ105 ℎ116 ℎ117 ℎ168 ℎ169 ℎ170 ℎ239 ℎ244
    grind (splits := 10000) (ematch := 0) only
  have ℎ398 : (p 90 ≤ p 147 ∨ p 147 ≤ p 91) := by
    clear * - ℎ173 ℎ174
    grind (splits := 10000) (ematch := 0) only
  have ℎ399 : (p 184 ≤ p 28 ∨ p 54 ≤ p 155 ∨ p 153 ≤ p 8 ∨ p 24 ≤ p 101 ∨ p 8 ≤ p 119) := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ30 ℎ31
      ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60
      ℎ61 ℎ62 ℎ63 ℎ89 ℎ92 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121
      ℎ122 ℎ123 ℎ124 ℎ143 ℎ150 ℎ151 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ179 ℎ181 ℎ188 ℎ195
      ℎ196 ℎ197 ℎ203 ℎ206 ℎ215 ℎ221 ℎ222 ℎ223 ℎ224 ℎ244 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275
      ℎ281 ℎ282 ℎ284 ℎ286 ℎ296 ℎ297 ℎ300 ℎ302 ℎ323 ℎ332 ℎ333 ℎ335 ℎ336 ℎ337 ℎ340 ℎ341 ℎ346 ℎ353 ℎ355
      ℎ364 ℎ365 ℎ367 ℎ368 ℎ370 ℎ377 ℎ380 ℎ387 ℎ389 ℎ390 ℎ391 ℎ392 ℎ393 ℎ395 ℎ396 ℎ397 ℎ398
    grind (splits := 10000) (ematch := 0) only
  have ℎ400 : (p 91 ≤ p 125 ∨ p 114 ≤ p 91 ∨ p 124 ≤ p 23) := by
    clear * - ℎ41 ℎ60 ℎ61
    grind (splits := 10000) (ematch := 0) only
  have ℎ401 : (p 92 ≤ p 118 ∨ p 125 ≤ p 92 ∨ p 26 ≤ p 126) := by
    clear * - ℎ48 ℎ62 ℎ63
    grind (splits := 10000) (ematch := 0) only
  have ℎ402 : (p 24 ≤ p 101 ∨ p 54 ≤ p 155 ∨ p 153 ≤ p 8 ∨ p 8 ≤ p 119) := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41
      ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66
      ℎ67 ℎ68 ℎ69 ℎ89 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116
      ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ143 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159
      ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ169 ℎ170 ℎ171 ℎ179 ℎ188 ℎ195 ℎ196 ℎ198 ℎ203 ℎ204 ℎ205 ℎ206
      ℎ221 ℎ223 ℎ224 ℎ234 ℎ236 ℎ237 ℎ241 ℎ244 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ272 ℎ275 ℎ278 ℎ281 ℎ282
      ℎ284 ℎ286 ℎ296 ℎ297 ℎ300 ℎ302 ℎ303 ℎ323 ℎ325 ℎ328 ℎ333 ℎ335 ℎ336 ℎ337 ℎ340 ℎ341 ℎ349 ℎ352 ℎ353
      ℎ355 ℎ363 ℎ372 ℎ373 ℎ375 ℎ377 ℎ378 ℎ379 ℎ380 ℎ382 ℎ386 ℎ387 ℎ389 ℎ390 ℎ399 ℎ400 ℎ401
    grind (splits := 10000) (ematch := 0) only
  have ℎ403 : (p 186 ≤ p 74 ∨ p 16 ≤ p 117 ∨ p 74 ≤ p 109 ∨ p 118 ≤ p 91) := by
    clear * - ℎ30 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ49 ℎ50 ℎ51 ℎ172 ℎ173 ℎ174 ℎ205
    grind (splits := 10000) (ematch := 0) only
  have ℎ404 : ((p 118 ≤ p 91 ∨ p 92 ≤ p 118) ∨ p 114 < p 84 ∨ ¬((p 114 ≤ p 85 ∨ p 86 ≤ p 114)) ∨
      ¬((p 125 ≤ p 86 ∨ p 87 ≤ p 125)) ∨ ¬((p 125 ≤ p 84 ∨ p 85 ≤ p 125)) ∨ p 11 ≤ p 175 ∨
      p 74 ≤ p 109 ∨ p 16 ≤ p 117) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ49 ℎ50 ℎ51
      ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ124 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153
      ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ160 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ179 ℎ195 ℎ203 ℎ205 ℎ234 ℎ236
      ℎ241 ℎ255 ℎ264 ℎ272 ℎ275 ℎ278 ℎ284 ℎ286 ℎ303 ℎ318 ℎ323 ℎ328 ℎ335 ℎ349 ℎ353 ℎ355 ℎ400 ℎ401 ℎ403
    grind (splits := 10000) (ematch := 0) only
  have ℎ405 : (p 67 ≤ p 184 ∨ p 87 ≤ p 174 ∨ p 173 ≤ p 69) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ150 ℎ151 ℎ167
    grind (splits := 10000) (ematch := 0) only
  have ℎ406 : (p 11 ≤ p 175 ∨ p 93 < p 118 ∨ p 21 ≤ p 184 ∨ p 75 < p 109) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44
      ℎ45 ℎ46 ℎ47 ℎ48 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ124 ℎ144 ℎ145
      ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164
      ℎ165 ℎ166 ℎ167 ℎ173 ℎ174 ℎ175 ℎ176 ℎ179 ℎ195 ℎ203 ℎ233 ℎ236 ℎ237 ℎ247 ℎ255 ℎ264 ℎ270 ℎ275 ℎ278
      ℎ284 ℎ286 ℎ303 ℎ318 ℎ323 ℎ328 ℎ335 ℎ346 ℎ349 ℎ353 ℎ355 ℎ363 ℎ379 ℎ382 ℎ404 ℎ405
    grind (splits := 10000) (ematch := 0) only
  have ℎ407 : (p 109 ≤ p 75 ∨ p 153 ≤ p 8 ∨ p 8 ≤ p 110) := by
    clear * - ℎ31 ℎ32 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ179 ℎ255 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ408 : (p 21 ≤ p 184 ∨ p 153 ≤ p 8 ∨ p 54 ≤ p 155 ∨ p 8 ≤ p 119 ∨ p 100 ≤ p 49) := by
    clear * - ℎ0 ℎ1 ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27
      ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56
      ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ89 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100
      ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ143 ℎ144 ℎ145
      ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ169 ℎ170 ℎ171 ℎ179 ℎ181
      ℎ188 ℎ195 ℎ196 ℎ198 ℎ203 ℎ205 ℎ206 ℎ223 ℎ224 ℎ237 ℎ244 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ278
      ℎ281 ℎ284 ℎ286 ℎ296 ℎ297 ℎ298 ℎ300 ℎ302 ℎ303 ℎ318 ℎ323 ℎ325 ℎ333 ℎ335 ℎ336 ℎ337 ℎ353 ℎ355 ℎ363
      ℎ369 ℎ372 ℎ373 ℎ374 ℎ375 ℎ377 ℎ378 ℎ379 ℎ402 ℎ406 ℎ407
    grind (splits := 10000) (ematch := 0) only
  have ℎ409 : (p 101 < p 26 ∨ p 29 < p 101 ∨ ¬((p 101 ≤ p 23 ∨ p 24 ≤ p 101)) ∨ p 49 ≤ p 184 ∨
      p 184 ≤ p 28 ∨ p 100 ≤ p 49) := by
    clear * - ℎ12 ℎ13 ℎ14 ℎ40 ℎ41 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ143 ℎ200 ℎ206 ℎ255 ℎ281 ℎ299
      ℎ300 ℎ302 ℎ303 ℎ323 ℎ335 ℎ352 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ410 : (p 49 ≤ p 184 ∨ ¬((p 101 ≤ p 23 ∨ p 24 ≤ p 101)) ∨ p 29 < p 101 ∨ p 184 ≤ p 28 ∨
      p 100 ≤ p 49) := by
    clear * - ℎ13 ℎ14 ℎ48 ℎ49 ℎ50 ℎ51 ℎ409
    grind (splits := 10000) (ematch := 0) only
  have ℎ411 : (p 101 < p 16 ∨ ¬((p 101 ≤ p 17 ∨ p 18 ≤ p 101)) ∨ p 19 < p 101 ∨ p 101 < p 10 ∨
      ¬((p 101 ≤ p 11 ∨ p 12 ≤ p 101))) := by
    clear * - ℎ26 ℎ27 ℎ28 ℎ29 ℎ190
    grind (splits := 10000) (ematch := 0) only
  have ℎ412 : (p 159 ≤ p 46 ∨ p 39 ≤ p 173) := by
    clear * - ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ124 ℎ125 ℎ126 ℎ127 ℎ128 ℎ129
      ℎ130 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ179 ℎ255 ℎ328 ℎ349
    grind (splits := 10000) (ematch := 0) only
  have ℎ413 : (p 39 ≤ p 173 ∨ p 19 < p 101 ∨ p 173 ≤ p 18 ∨ p 117 < p 10 ∨ p 16 ≤ p 117) := by
    clear * - ℎ13 ℎ14 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62
      ℎ63 ℎ89 ℎ143 ℎ206 ℎ211 ℎ255 ℎ281 ℎ300 ℎ302 ℎ316 ℎ317 ℎ323 ℎ353 ℎ411 ℎ412
    grind (splits := 10000) (ematch := 0) only
  have ℎ414 : (p 8 ≤ p 119 ∨ p 54 ≤ p 155 ∨ p 153 ≤ p 8 ∨ p 173 ≤ p 18 ∨ ¬((p 118 ≤ p 91 ∨
      p 92 ≤ p 118)) ∨ p 100 ≤ p 49) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ31 ℎ32 ℎ33
      ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62
      ℎ63 ℎ89 ℎ92 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123
      ℎ124 ℎ143 ℎ150 ℎ151 ℎ152 ℎ153 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ179 ℎ188 ℎ195 ℎ196
      ℎ198 ℎ203 ℎ204 ℎ206 ℎ215 ℎ222 ℎ223 ℎ224 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ282
      ℎ284 ℎ286 ℎ289 ℎ298 ℎ300 ℎ302 ℎ323 ℎ325 ℎ335 ℎ337 ℎ339 ℎ340 ℎ341 ℎ342 ℎ347 ℎ353 ℎ367 ℎ368 ℎ370
      ℎ377 ℎ393 ℎ395 ℎ397 ℎ398 ℎ402 ℎ408 ℎ410 ℎ413
    grind (splits := 10000) (ematch := 0) only
  have ℎ415 : (p 54 ≤ p 155 ∨ p 153 ≤ p 8) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43
      ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ102 ℎ103 ℎ104 ℎ105
      ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173
      ℎ174 ℎ179 ℎ188 ℎ195 ℎ197 ℎ203 ℎ204 ℎ221 ℎ222 ℎ223 ℎ256 ℎ264 ℎ275 ℎ284 ℎ286 ℎ298 ℎ323 ℎ335 ℎ342
      ℎ347 ℎ353 ℎ355 ℎ360 ℎ364 ℎ365 ℎ368 ℎ375 ℎ377 ℎ389 ℎ390 ℎ402 ℎ408 ℎ410 ℎ414
    grind (splits := 10000) (ematch := 0) only
  have ℎ416 : (p 105 < p 72 ∨ ¬((p 105 ≤ p 73 ∨ p 74 ≤ p 105)) ∨ p 75 < p 105 ∨ p 105 < p 66 ∨
      ¬((p 105 ≤ p 67 ∨ p 68 ≤ p 105))) := by
    clear * - ℎ133 ℎ134 ℎ135 ℎ136 ℎ225
    grind (splits := 10000) (ematch := 0) only
  have ℎ417 : (p 73 ≤ p 116 ∨ p 105 ≤ p 73 ∨ p 115 ≤ p 13) := by
    clear * - ℎ23 ℎ43 ℎ44
    grind (splits := 10000) (ematch := 0) only
  have ℎ418 : (p 71 ≤ p 116 ∨ p 116 < p 73) := by
    clear * - ℎ135 ℎ136 ℎ137 ℎ138
    grind (splits := 10000) (ematch := 0) only
  have ℎ419 : (p 116 < p 73 ∨ ¬((p 116 ≤ p 74 ∨ p 75 ≤ p 116))) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ229 ℎ418
    grind (splits := 10000) (ematch := 0) only
  have ℎ420 : (p 109 ≤ p 75 ∨ p 155 ≤ p 8) := by
    clear * - ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ89 ℎ118 ℎ119 ℎ120
      ℎ121 ℎ122 ℎ123 ℎ124 ℎ143 ℎ179 ℎ195 ℎ196 ℎ203 ℎ206 ℎ255 ℎ256 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ300
      ℎ302 ℎ335 ℎ337 ℎ339 ℎ340 ℎ341 ℎ342 ℎ347
    grind (splits := 10000) (ematch := 0) only
  have ℎ421 : (p 147 < p 69 ∨ ¬((p 147 ≤ p 74 ∨ p 75 ≤ p 147)) ∨ ¬((p 147 ≤ p 70 ∨ p 71 ≤ p 147)) ∨
      ¬((p 147 ≤ p 72 ∨ p 73 ≤ p 147))) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ231
    grind (splits := 10000) (ematch := 0) only
  have ℎ422 : (p 166 ≤ p 46 ∨ p 46 ≤ p 148 ∨ p 147 ≤ p 74) := by
    clear * - ℎ103 ℎ104 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140
    grind (splits := 10000) (ematch := 0) only
  have ℎ423 : (p 70 ≤ p 109 ∨ p 16 ≤ p 117 ∨ p 116 ≤ p 70) := by
    clear * - ℎ30 ℎ45 ℎ46
    grind (splits := 10000) (ematch := 0) only
  have ℎ424 : (p 166 ≤ p 46 ∨ ¬((p 109 ≤ p 67 ∨ p 68 ≤ p 109)) ∨ ¬((p 109 ≤ p 71 ∨ p 72 ≤ p 109)) ∨
      p 75 < p 109 ∨ p 155 ≤ p 8 ∨ ¬((p 116 ≤ p 68 ∨ p 69 ≤ p 116)) ∨ ¬((p 116 ≤ p 66 ∨
      p 67 ≤ p 116)) ∨ p 147 < p 69) := by
    clear * - ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ89 ℎ92 ℎ93 ℎ94
      ℎ95 ℎ102 ℎ103 ℎ104 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ135 ℎ136 ℎ137 ℎ138 ℎ143 ℎ179 ℎ195 ℎ196
      ℎ203 ℎ206 ℎ224 ℎ226 ℎ229 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ300
      ℎ302 ℎ335 ℎ337 ℎ339 ℎ340 ℎ341 ℎ342 ℎ347 ℎ360 ℎ361 ℎ382 ℎ421 ℎ422 ℎ423
    grind (splits := 10000) (ematch := 0) only
  have ℎ425 : (p 179 ≤ p 56 ∨ p 11 ≤ p 175 ∨ p 155 ≤ p 8 ∨ p 71 ≤ p 116 ∨ p 39 ≤ p 166 ∨
      p 96 ≤ p 39) := by
    clear * - ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ102 ℎ103
      ℎ104 ℎ105 ℎ124 ℎ135 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ195 ℎ203 ℎ264 ℎ275
      ℎ284 ℎ286 ℎ318 ℎ335 ℎ342 ℎ347 ℎ355 ℎ361
    grind (splits := 10000) (ematch := 0) only
  have ℎ426 : (p 39 ≤ p 166 ∨ p 71 ≤ p 116 ∨ p 159 ≤ p 38 ∨ p 155 ≤ p 8 ∨ p 11 ≤ p 175) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ87
      ℎ88 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ108 ℎ109 ℎ110
      ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ135 ℎ160 ℎ179 ℎ187 ℎ203
      ℎ209 ℎ221 ℎ224 ℎ252 ℎ254 ℎ255 ℎ256 ℎ258 ℎ261 ℎ262 ℎ263 ℎ264 ℎ284 ℎ286 ℎ296 ℎ297 ℎ308 ℎ330 ℎ331
      ℎ333 ℎ335 ℎ361 ℎ415 ℎ425
    grind (splits := 10000) (ematch := 0) only
  have ℎ427 : (p 116 < p 71 ∨ ¬((p 116 ≤ p 72 ∨ p 73 ≤ p 116)) ∨ ¬((p 116 ≤ p 74 ∨
      p 75 ≤ p 116))) := by
    clear * - ℎ127 ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ229
    grind (splits := 10000) (ematch := 0) only
  have ℎ428 : ((p 109 ≤ p 71 ∨ p 72 ≤ p 109) ∨ p 147 < p 69 ∨ p 159 ≤ p 38 ∨ p 155 ≤ p 8 ∨
      p 11 ≤ p 175 ∨ ¬((p 116 ≤ p 74 ∨ p 75 ≤ p 116))) := by
    clear * - ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ89 ℎ92 ℎ93 ℎ94
      ℎ95 ℎ102 ℎ103 ℎ104 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ136 ℎ143 ℎ179 ℎ195 ℎ196 ℎ203 ℎ206 ℎ213
      ℎ224 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ300 ℎ302 ℎ335 ℎ337 ℎ339
      ℎ340 ℎ341 ℎ342 ℎ347 ℎ361 ℎ421 ℎ422 ℎ426 ℎ427
    grind (splits := 10000) (ematch := 0) only
  have ℎ429 : (p 11 ≤ p 175 ∨ ¬((p 109 ≤ p 67 ∨ p 68 ≤ p 109)) ∨ p 155 ≤ p 8 ∨ p 147 < p 69) := by
    clear * - ℎ13 ℎ14 ℎ15 ℎ20 ℎ21 ℎ22 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48
      ℎ49 ℎ50 ℎ51 ℎ70 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ92 ℎ93 ℎ94 ℎ102 ℎ103
      ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ127 ℎ128 ℎ129 ℎ130
      ℎ135 ℎ143 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ160
      ℎ179 ℎ187 ℎ195 ℎ203 ℎ206 ℎ211 ℎ213 ℎ216 ℎ221 ℎ255 ℎ256 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ297 ℎ300
      ℎ318 ℎ327 ℎ328 ℎ329 ℎ330 ℎ331 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ348 ℎ349 ℎ351 ℎ355 ℎ356 ℎ358 ℎ360 ℎ361
      ℎ362 ℎ382 ℎ415 ℎ416 ℎ417 ℎ419 ℎ420 ℎ424 ℎ428
    grind (splits := 10000) (ematch := 0) only
  have ℎ430 : (p 18 ≤ p 119 ∨ p 116 ≤ p 72 ∨ p 175 ≤ p 18) := by
    clear * - ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ366
    grind (splits := 10000) (ematch := 0) only
  have ℎ431 : (p 175 ≤ p 18 ∨ p 155 ≤ p 8 ∨ p 147 < p 69 ∨ ¬((p 109 ≤ p 67 ∨ p 68 ≤ p 109)) ∨
      ¬((p 116 ≤ p 68 ∨ p 69 ≤ p 116)) ∨ ¬((p 116 ≤ p 66 ∨ p 67 ≤ p 116)) ∨ p 100 ≤ p 39) := by
    clear * - ℎ15 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ89 ℎ92 ℎ93
      ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ137 ℎ138 ℎ139 ℎ140 ℎ141 ℎ142 ℎ143
      ℎ179 ℎ195 ℎ196 ℎ203 ℎ206 ℎ216 ℎ224 ℎ226 ℎ229 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281
      ℎ282 ℎ284 ℎ286 ℎ300 ℎ302 ℎ321 ℎ335 ℎ337 ℎ339 ℎ340 ℎ341 ℎ342 ℎ347 ℎ361 ℎ366 ℎ393 ℎ421 ℎ423 ℎ430
    grind (splits := 10000) (ematch := 0) only
  have ℎ432 : (p 38 ≤ p 142 ∨ p 49 ≤ p 179) := by
    clear * - ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ92 ℎ124 ℎ211 ℎ264
    grind (splits := 10000) (ematch := 0) only
  have ℎ433 : (p 175 ≤ p 18 ∨ p 155 ≤ p 8 ∨ p 147 < p 69) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28
      ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ70 ℎ92 ℎ93 ℎ94
      ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ127
      ℎ128 ℎ129 ℎ130 ℎ131 ℎ132 ℎ137 ℎ138 ℎ139 ℎ140 ℎ143 ℎ179 ℎ187 ℎ195 ℎ203 ℎ206 ℎ211 ℎ212 ℎ216 ℎ221
      ℎ224 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ284 ℎ286 ℎ297 ℎ321 ℎ329 ℎ330 ℎ331 ℎ335
      ℎ337 ℎ341 ℎ342 ℎ347 ℎ351 ℎ360 ℎ361 ℎ366 ℎ415 ℎ421 ℎ431 ℎ432
    grind (splits := 10000) (ematch := 0) only
  have ℎ434 : (p 147 < p 69 ∨ p 155 ≤ p 8) := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ129 ℎ130 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155
      ℎ156 ℎ157 ℎ158 ℎ159 ℎ179 ℎ198 ℎ255 ℎ328 ℎ349 ℎ429 ℎ433
    grind (splits := 10000) (ematch := 0) only
  have ℎ435 : (p 105 ≤ p 67 ∨ p 67 ≤ p 116) := by
    clear * - ℎ23 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ124 ℎ143 ℎ195
      ℎ203 ℎ206 ℎ255 ℎ264 ℎ275 ℎ281 ℎ284 ℎ286 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347
    grind (splits := 10000) (ematch := 0) only
  have ℎ436 : (p 68 ≤ p 109 ∨ ¬((p 116 ≤ p 74 ∨ p 75 ≤ p 116)) ∨ ¬((p 116 ≤ p 72 ∨ p 73 ≤ p 116)) ∨
      ¬((p 116 ≤ p 70 ∨ p 71 ≤ p 116)) ∨ p 105 < p 66) := by
    clear * - ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48
      ℎ49 ℎ50 ℎ51 ℎ124 ℎ129 ℎ130 ℎ143 ℎ195 ℎ203 ℎ206 ℎ225 ℎ229 ℎ255 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286
      ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ417 ℎ419 ℎ427 ℎ435
    grind (splits := 10000) (ematch := 0) only
  have ℎ437 : (p 66 ≤ p 105 ∨ p 153 ≤ p 51 ∨ p 49 ≤ p 186 ∨ p 104 ≤ p 1) := by
    clear * - ℎ21 ℎ22 ℎ92 ℎ93 ℎ94 ℎ95 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171
      ℎ187 ℎ264 ℎ361 ℎ415
    grind (splits := 10000) (ematch := 0) only
  have ℎ438 : (p 90 < p 174 ∨ ¬((p 154 ≤ p 86 ∨ p 87 ≤ p 154)) ∨ ¬((p 154 ≤ p 84 ∨ p 85 ≤ p 154)) ∨
      ¬((p 147 ≤ p 85 ∨ p 86 ≤ p 147)) ∨ p 173 ≤ p 46 ∨ ¬((p 174 ≤ p 84 ∨ p 85 ≤ p 174)) ∨
      p 69 ≤ p 147) := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113
      ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158
      ℎ159 ℎ171 ℎ173 ℎ174 ℎ175 ℎ176 ℎ179 ℎ223 ℎ224 ℎ239 ℎ249 ℎ252 ℎ254 ℎ255 ℎ256 ℎ258 ℎ261 ℎ262 ℎ263
      ℎ328 ℎ349 ℎ361 ℎ375
    grind (splits := 10000) (ematch := 0) only
  have ℎ439 : (p 88 < p 174 ∨ ¬((p 174 ≤ p 86 ∨ p 87 ≤ p 174)) ∨ ¬((p 174 ≤ p 84 ∨
      p 85 ≤ p 174))) := by
    clear * - ℎ169 ℎ170 ℎ171 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ247
    grind (splits := 10000) (ematch := 0) only
  have ℎ440 : (p 6 ≤ p 119 ∨ p 155 ≤ p 8 ∨ p 118 ≤ p 93) := by
    clear * - ℎ12 ℎ13 ℎ14 ℎ15 ℎ49 ℎ50 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ256
    grind (splits := 10000) (ematch := 0) only
  have ℎ441 : (p 118 ≤ p 93 ∨ p 155 ≤ p 8) := by
    clear * - ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ118
      ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ172 ℎ173
      ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ183 ℎ203 ℎ256 ℎ264 ℎ296 ℎ297 ℎ359 ℎ440
    grind (splits := 10000) (ematch := 0) only
  have ℎ442 : (p 1 ≤ p 153 ∨ p 84 ≤ p 114) := by
    clear * - ℎ39 ℎ40 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ203 ℎ258 ℎ264 ℎ284 ℎ286 ℎ296 ℎ297 ℎ333 ℎ335
    grind (splits := 10000) (ematch := 0) only
  have ℎ443 : (p 166 ≤ p 46 ∨ p 147 < p 69 ∨ ¬((p 147 ≤ p 70 ∨ p 71 ≤ p 147))) := by
    clear * - ℎ92 ℎ93 ℎ94 ℎ95 ℎ103 ℎ104 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ136 ℎ179 ℎ224 ℎ252 ℎ254 ℎ255
      ℎ256 ℎ261 ℎ262 ℎ263 ℎ421 ℎ422
    grind (splits := 10000) (ematch := 0) only
  have ℎ444 : (p 109 ≤ p 71 ∨ p 155 ≤ p 8) := by
    clear * - ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ73 ℎ74 ℎ75
      ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ89 ℎ92 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107
      ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ129 ℎ130 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ137
      ℎ138 ℎ139 ℎ140 ℎ143 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ150 ℎ151 ℎ152 ℎ153 ℎ160 ℎ179 ℎ187 ℎ195 ℎ196
      ℎ198 ℎ203 ℎ206 ℎ211 ℎ213 ℎ216 ℎ221 ℎ224 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ282
      ℎ284 ℎ286 ℎ296 ℎ297 ℎ300 ℎ302 ℎ318 ℎ330 ℎ331 ℎ333 ℎ335 ℎ337 ℎ339 ℎ340 ℎ341 ℎ342 ℎ347 ℎ351 ℎ360
      ℎ361 ℎ366 ℎ382 ℎ393 ℎ415 ℎ420 ℎ421 ℎ427 ℎ429 ℎ430 ℎ443
    grind (splits := 10000) (ematch := 0) only
  have ℎ445 : (p 71 < p 109 ∨ p 109 ≤ p 73) := by
    clear * - ℎ135 ℎ136 ℎ137 ℎ138
    grind (splits := 10000) (ematch := 0) only
  have ℎ446 : p 155 ≤ p 8 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ6 ℎ7 ℎ8 ℎ9 ℎ10 ℎ11 ℎ12 ℎ13 ℎ14 ℎ15 ℎ18 ℎ19 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26
      ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ70 ℎ89
      ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117
      ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ131 ℎ132 ℎ133 ℎ134 ℎ135 ℎ136 ℎ137 ℎ138 ℎ139 ℎ140 ℎ143 ℎ150
      ℎ151 ℎ152 ℎ153 ℎ154 ℎ155 ℎ156 ℎ157 ℎ158 ℎ159 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ172 ℎ179 ℎ187 ℎ195
      ℎ196 ℎ197 ℎ203 ℎ206 ℎ211 ℎ212 ℎ215 ℎ221 ℎ222 ℎ223 ℎ224 ℎ226 ℎ233 ℎ234 ℎ252 ℎ254 ℎ255 ℎ256 ℎ261
      ℎ262 ℎ263 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ297 ℎ300 ℎ302 ℎ328 ℎ329 ℎ330 ℎ331 ℎ335 ℎ337 ℎ339 ℎ340
      ℎ341 ℎ342 ℎ347 ℎ349 ℎ351 ℎ360 ℎ361 ℎ364 ℎ366 ℎ382 ℎ393 ℎ395 ℎ413 ℎ415 ℎ420 ℎ423 ℎ432 ℎ434 ℎ436
      ℎ437 ℎ438 ℎ439 ℎ441 ℎ442 ℎ444 ℎ445
    grind (splits := 10000) (ematch := 0) only
  have ℎ447 : (p 96 ≤ p 57 ∨ p 124 ≤ p 3) := by
    clear * - ℎ5 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ179 ℎ263 ℎ278
    grind (splits := 10000) (ematch := 0) only
  have ℎ448 : p 0 ≤ p 124 := by
    clear * - ℎ0 ℎ1 ℎ39 ℎ40 ℎ41 ℎ203 ℎ264 ℎ284 ℎ286 ℎ296 ℎ297 ℎ303 ℎ333 ℎ335
    grind (splits := 10000) (ematch := 0) only
  have ℎ449 : p 3 < p 124 := by
    clear * - ℎ6 ℎ7 ℎ8 ℎ9 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ89 ℎ143 ℎ184 ℎ206 ℎ255 ℎ281 ℎ300 ℎ302
      ℎ323 ℎ353 ℎ448
    grind (splits := 10000) (ematch := 0) only
  have ℎ450 : p 48 ≤ p 96 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ90 ℎ91 ℎ92 ℎ93 ℎ94 ℎ95 ℎ188 ℎ261 ℎ262 ℎ263 ℎ446
    grind (splits := 10000) (ematch := 0) only
  have ℎ451 : p 96 < p 56 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ94 ℎ95 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ188 ℎ217 ℎ261 ℎ262 ℎ263 ℎ446
      ℎ447 ℎ449 ℎ450
    grind (splits := 10000) (ematch := 0) only
  have ℎ452 : (p 21 ≤ p 184 ∨ p 184 ≤ p 56 ∨ p 95 ≤ p 21) := by
    clear * - ℎ3 ℎ4 ℎ451
    grind (splits := 10000) (ematch := 0) only
  have ℎ453 : p 0 ≤ p 104 := by
    clear * - ℎ20 ℎ31 ℎ32 ℎ33 ℎ70 ℎ71 ℎ72 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86
      ℎ124 ℎ195 ℎ211 ℎ297 ℎ342 ℎ347
    grind (splits := 10000) (ematch := 0) only
  have ℎ454 : (p 67 ≤ p 184 ∨ ¬((p 105 ≤ p 73 ∨ p 74 ≤ p 105)) ∨ ¬((p 105 ≤ p 71 ∨ p 72 ≤ p 105)) ∨
      p 184 ≤ p 28) := by
    clear * - ℎ21 ℎ22 ℎ23 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ108 ℎ109
      ℎ110 ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ124 ℎ127 ℎ128 ℎ129 ℎ130 ℎ143 ℎ160 ℎ188 ℎ195 ℎ203 ℎ206
      ℎ225 ℎ255 ℎ258 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ329 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ446 ℎ453
    grind (splits := 10000) (ematch := 0) only
  have ℎ455 : (p 173 ≤ p 18 ∨ p 118 ≤ p 87 ∨ p 88 < p 174) := by
    clear * - ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ124 ℎ150 ℎ151 ℎ163
      ℎ164 ℎ165 ℎ166 ℎ195 ℎ203 ℎ264 ℎ284 ℎ286 ℎ335 ℎ342 ℎ347 ℎ393 ℎ439
    grind (splits := 10000) (ematch := 0) only
  have ℎ456 : (p 173 < p 11 ∨ p 184 ≤ p 28 ∨ p 118 ≤ p 87) := by
    clear * - ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47
      ℎ48 ℎ49 ℎ50 ℎ51 ℎ124 ℎ137 ℎ138 ℎ139 ℎ140 ℎ143 ℎ150 ℎ151 ℎ152 ℎ153 ℎ168 ℎ195 ℎ197 ℎ198 ℎ203
      ℎ206 ℎ233 ℎ255 ℎ264 ℎ275 ℎ281 ℎ284 ℎ286 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ366 ℎ393 ℎ427 ℎ430 ℎ454 ℎ455
    grind (splits := 10000) (ematch := 0) only
  have ℎ457 : (p 96 ≤ p 39 ∨ p 38 ≤ p 96) := by
    clear * - ℎ71 ℎ72
    grind (splits := 10000) (ematch := 0) only
  have ℎ458 : (p 96 < p 42 ∨ p 96 < p 38 ∨ p 95 ≤ p 11 ∨ p 11 ≤ p 173 ∨ p 173 ≤ p 46) := by
    clear * - ℎ3 ℎ4 ℎ5 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83
      ℎ84 ℎ85 ℎ86 ℎ143 ℎ179 ℎ207 ℎ255 ℎ278 ℎ300 ℎ449
    grind (splits := 10000) (ematch := 0) only
  have ℎ459 : (p 95 ≤ p 11 ∨ p 96 < p 38 ∨ p 11 ≤ p 173 ∨ p 173 ≤ p 46) := by
    clear * - ℎ3 ℎ4 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ458
    grind (splits := 10000) (ematch := 0) only
  have ℎ460 : (p 11 ≤ p 173 ∨ p 95 ≤ p 11 ∨ p 173 ≤ p 46) := by
    clear * - ℎ3 ℎ4 ℎ73 ℎ74 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82 ℎ83 ℎ84 ℎ85 ℎ86 ℎ457 ℎ459
    grind (splits := 10000) (ematch := 0) only
  have ℎ461 : (p 52 ≤ p 96 ∨ p 21 ≤ p 186 ∨ p 186 ≤ p 56 ∨ p 2 ≤ p 113) := by
    clear * - ℎ4 ℎ38 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105
    grind (splits := 10000) (ematch := 0) only
  have ℎ462 : (p 56 ≤ p 96 ∨ p 21 ≤ p 186 ∨ p 186 ≤ p 56 ∨ p 2 ≤ p 113) := by
    clear * - ℎ4 ℎ38
    grind (splits := 10000) (ematch := 0) only
  have ℎ463 : (p 2 ≤ p 113 ∨ p 57 < p 96 ∨ p 96 < p 48 ∨ p 186 ≤ p 56 ∨ p 21 ≤ p 186) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ188 ℎ217 ℎ261 ℎ262 ℎ263 ℎ446 ℎ461 ℎ462
    grind (splits := 10000) (ematch := 0) only
  have ℎ464 : (p 95 ≤ p 29 ∨ p 124 ≤ p 3) := by
    clear * - ℎ3 ℎ4 ℎ5 ℎ48 ℎ49 ℎ50 ℎ51 ℎ52 ℎ53 ℎ60 ℎ61 ℎ62 ℎ63 ℎ323 ℎ353
    grind (splits := 10000) (ematch := 0) only
  have ℎ465 : (p 124 ≤ p 3 ∨ p 96 < p 48 ∨ p 21 ≤ p 186 ∨ p 186 ≤ p 56) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ48 ℎ49 ℎ60 ℎ61 ℎ62 ℎ63 ℎ94 ℎ95 ℎ98 ℎ99 ℎ100
      ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ160 ℎ187 ℎ188 ℎ199 ℎ217 ℎ258 ℎ261 ℎ262
      ℎ263 ℎ283 ℎ323 ℎ353 ℎ361 ℎ415 ℎ446 ℎ447 ℎ463 ℎ464
    grind (splits := 10000) (ematch := 0) only
  have ℎ466 : p 48 ≤ p 153 := by
    clear * - ℎ90 ℎ91 ℎ92 ℎ93 ℎ94 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ108 ℎ109 ℎ110
      ℎ111 ℎ112 ℎ113 ℎ160 ℎ221 ℎ258 ℎ331
    grind (splits := 10000) (ematch := 0) only
  have ℎ467 : (p 67 < p 105 ∨ ¬((p 105 ≤ p 73 ∨ p 74 ≤ p 105)) ∨ ¬((p 105 ≤ p 71 ∨
      p 72 ≤ p 105))) := by
    clear * - ℎ21 ℎ22 ℎ31 ℎ32 ℎ33 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ108 ℎ109 ℎ110
      ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ124 ℎ127 ℎ128 ℎ129 ℎ130 ℎ143 ℎ160 ℎ188 ℎ195 ℎ203 ℎ206 ℎ225
      ℎ255 ℎ258 ℎ264 ℎ275 ℎ281 ℎ282 ℎ284 ℎ286 ℎ329 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ446 ℎ453
    grind (splits := 10000) (ematch := 0) only
  have ℎ468 : (p 173 ≤ p 46 ∨ p 186 ≤ p 56 ∨ p 95 ≤ p 21 ∨ p 95 ≤ p 11) := by
    clear * - ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47
      ℎ48 ℎ49 ℎ50 ℎ51 ℎ92 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113
      ℎ114 ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ137 ℎ138 ℎ139 ℎ140 ℎ143 ℎ150 ℎ151 ℎ152
      ℎ153 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ177 ℎ178 ℎ179 ℎ187 ℎ188 ℎ195 ℎ197 ℎ198
      ℎ203 ℎ204 ℎ205 ℎ206 ℎ222 ℎ224 ℎ234 ℎ239 ℎ249 ℎ252 ℎ254 ℎ255 ℎ256 ℎ258 ℎ261 ℎ262 ℎ263 ℎ264 ℎ275
      ℎ281 ℎ284 ℎ286 ℎ330 ℎ334 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ361 ℎ364 ℎ366 ℎ375 ℎ393 ℎ398 ℎ415 ℎ427 ℎ430
      ℎ435 ℎ442 ℎ446 ℎ449 ℎ450 ℎ452 ℎ456 ℎ460 ℎ465 ℎ466 ℎ467
    grind (splits := 10000) (ematch := 0) only
  have ℎ469 : p 21 < p 95 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ48 ℎ49 ℎ60 ℎ61 ℎ62 ℎ63 ℎ108 ℎ109 ℎ110
      ℎ111 ℎ112 ℎ113 ℎ160 ℎ187 ℎ199 ℎ258 ℎ283 ℎ323 ℎ353 ℎ361 ℎ415 ℎ449 ℎ464
    grind (splits := 10000) (ematch := 0) only
  have ℎ470 : (p 95 ≤ p 11 ∨ p 11 ≤ p 175 ∨ p 175 ≤ p 46) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ75 ℎ76 ℎ77 ℎ78 ℎ79 ℎ80 ℎ81 ℎ82
      ℎ83 ℎ84 ℎ85 ℎ86 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ143 ℎ179 ℎ187
      ℎ203 ℎ207 ℎ221 ℎ255 ℎ278 ℎ284 ℎ286 ℎ300 ℎ330 ℎ335 ℎ361 ℎ415 ℎ432 ℎ449 ℎ451 ℎ466 ℎ469
    grind (splits := 10000) (ematch := 0) only
  have ℎ471 : (p 95 ≤ p 17 ∨ p 13 < p 95) := by
    clear * - ℎ24 ℎ25 ℎ26 ℎ27 ℎ28 ℎ29 ℎ30 ℎ31
    grind (splits := 10000) (ematch := 0) only
  have ℎ472 : p 10 ≤ p 95 := by
    clear * - ℎ2 ℎ31 ℎ32 ℎ33 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ114 ℎ115 ℎ116 ℎ117 ℎ124 ℎ160 ℎ188 ℎ195
      ℎ258 ℎ264 ℎ342 ℎ347 ℎ446
    grind (splits := 10000) (ematch := 0) only
  have ℎ473 : (p 11 < p 95 ∨ ¬((p 95 ≤ p 17 ∨ p 18 ≤ p 95))) := by
    clear * - ℎ3 ℎ4 ℎ5 ℎ20 ℎ21 ℎ22 ℎ23 ℎ24 ℎ25 ℎ26 ℎ27 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ143
      ℎ179 ℎ189 ℎ255 ℎ278 ℎ337 ℎ449 ℎ472
    grind (splits := 10000) (ematch := 0) only
  have ℎ474 : p 11 < p 95 := by
    clear * - ℎ20 ℎ21 ℎ22 ℎ23 ℎ471 ℎ473
    grind (splits := 10000) (ematch := 0) only
  have ℎ475 : p 49 ≤ p 186 := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ20 ℎ21 ℎ22 ℎ31 ℎ32 ℎ33 ℎ38 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49
      ℎ50 ℎ51 ℎ54 ℎ55 ℎ56 ℎ57 ℎ58 ℎ59 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ87 ℎ88 ℎ92 ℎ93 ℎ94
      ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ108 ℎ109 ℎ110 ℎ111 ℎ112 ℎ113 ℎ114
      ℎ115 ℎ116 ℎ117 ℎ118 ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ124 ℎ129 ℎ130 ℎ143 ℎ150 ℎ151 ℎ152 ℎ153 ℎ154 ℎ155
      ℎ156 ℎ157 ℎ158 ℎ159 ℎ160 ℎ161 ℎ162 ℎ163 ℎ164 ℎ165 ℎ166 ℎ167 ℎ168 ℎ169 ℎ170 ℎ171 ℎ179 ℎ187 ℎ188
      ℎ195 ℎ198 ℎ203 ℎ206 ℎ216 ℎ221 ℎ224 ℎ234 ℎ236 ℎ237 ℎ238 ℎ241 ℎ244 ℎ252 ℎ254 ℎ255 ℎ256 ℎ258 ℎ261
      ℎ262 ℎ263 ℎ264 ℎ265 ℎ267 ℎ272 ℎ273 ℎ275 ℎ278 ℎ281 ℎ282 ℎ284 ℎ286 ℎ296 ℎ297 ℎ303 ℎ323 ℎ328 ℎ329
      ℎ330 ℎ333 ℎ334 ℎ335 ℎ337 ℎ341 ℎ342 ℎ347 ℎ349 ℎ353 ℎ361 ℎ363 ℎ372 ℎ393 ℎ400 ℎ401 ℎ415 ℎ432 ℎ442
      ℎ446 ℎ449 ℎ451 ℎ453 ℎ466 ℎ469 ℎ470 ℎ474
    grind (splits := 10000) (ematch := 0) only
  have ℎ476 : (p 39 ≤ p 173 ∨ p 142 ≤ p 39 ∨ p 84 ≤ p 143) := by
    clear * - ℎ93 ℎ94 ℎ144 ℎ145 ℎ146 ℎ147 ℎ148 ℎ149 ℎ318
    grind (splits := 10000) (ematch := 0) only
  have ℎ477 : (p 143 ≤ p 87 ∨ p 86 ≤ p 114) := by
    clear * - ℎ39 ℎ40 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ165 ℎ166 ℎ188 ℎ203 ℎ264
      ℎ284 ℎ286 ℎ296 ℎ297 ℎ330 ℎ333 ℎ335 ℎ361 ℎ446 ℎ466
    grind (splits := 10000) (ematch := 0) only
  have ℎ478 : (p 85 ≤ p 125 ∨ ¬((p 114 ≤ p 89 ∨ p 90 ≤ p 114)) ∨ ¬((p 114 ≤ p 91 ∨
      p 92 ≤ p 114))) := by
    clear * - ℎ41 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ163 ℎ164 ℎ165 ℎ166 ℎ187 ℎ236 ℎ278 ℎ303
      ℎ335 ℎ361 ℎ415 ℎ442
    grind (splits := 10000) (ematch := 0) only
  have ℎ479 : (p 184 ≤ p 56 ∨ p 143 < p 84 ∨ p 186 ≤ p 56) := by
    clear * - ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64 ℎ65 ℎ66 ℎ67
      ℎ68 ℎ69 ℎ95 ℎ96 ℎ97 ℎ98 ℎ99 ℎ100 ℎ101 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ118
      ℎ119 ℎ120 ℎ121 ℎ122 ℎ123 ℎ168 ℎ169 ℎ170 ℎ172 ℎ173 ℎ174 ℎ187 ℎ188 ℎ203 ℎ204 ℎ205 ℎ236 ℎ238 ℎ256
      ℎ261 ℎ262 ℎ263 ℎ264 ℎ278 ℎ284 ℎ286 ℎ296 ℎ297 ℎ303 ℎ330 ℎ333 ℎ335 ℎ361 ℎ375 ℎ379 ℎ415 ℎ442 ℎ446
      ℎ449 ℎ450 ℎ452 ℎ465 ℎ466 ℎ469 ℎ477 ℎ478
    grind (splits := 10000) (ematch := 0) only
  have ℎ480 : (p 186 ≤ p 56 ∨ p 143 < p 84) := by
    clear * - ℎ2 ℎ3 ℎ4 ℎ5 ℎ39 ℎ40 ℎ41 ℎ42 ℎ43 ℎ44 ℎ45 ℎ46 ℎ47 ℎ48 ℎ49 ℎ50 ℎ51 ℎ60 ℎ61 ℎ62 ℎ63 ℎ64
      ℎ65 ℎ66 ℎ67 ℎ68 ℎ69 ℎ92 ℎ93 ℎ94 ℎ95 ℎ102 ℎ103 ℎ104 ℎ105 ℎ106 ℎ107 ℎ114 ℎ115 ℎ116 ℎ117 ℎ163
      ℎ164 ℎ165 ℎ166 ℎ167 ℎ172 ℎ173 ℎ174 ℎ175 ℎ176 ℎ187 ℎ188 ℎ203 ℎ205 ℎ222 ℎ236 ℎ241 ℎ264 ℎ278 ℎ284
      ℎ286 ℎ296 ℎ297 ℎ303 ℎ323 ℎ330 ℎ333 ℎ335 ℎ353 ℎ361 ℎ375 ℎ415 ℎ442 ℎ446 ℎ449 ℎ450 ℎ465 ℎ466 ℎ477
      ℎ479
    grind (splits := 10000) (ematch := 0) only
  have ℎ481 : False := by
    clear * - ℎ3 ℎ4 ℎ203 ℎ215 ℎ221 ℎ223 ℎ284 ℎ286 ℎ335 ℎ351 ℎ432 ℎ451 ℎ468 ℎ469 ℎ474 ℎ475 ℎ476 ℎ480
    grind (splits := 10000) (ematch := 0) only
  exact ℎ481

private def FiveRuns.value (d : FiveRuns) : ℕ → ℕ
  | 0 => d.c 0 1 0
  | 1 => d.c 0 1 1
  | 2 => d.c 0 1 2
  | 3 => d.c 0 1 3
  | 4 => d.c 0 1 4
  | 5 => d.c 0 1 5
  | 6 => d.c 0 1 6
  | 7 => d.c 0 1 7
  | 8 => d.c 0 1 8
  | 9 => d.c 0 1 9
  | 10 => d.c 0 2 0
  | 11 => d.c 0 2 1
  | 12 => d.c 0 2 2
  | 13 => d.c 0 2 3
  | 14 => d.c 0 2 4
  | 15 => d.c 0 2 5
  | 16 => d.c 0 2 6
  | 17 => d.c 0 2 7
  | 18 => d.c 0 2 8
  | 19 => d.c 0 2 9
  | 20 => d.c 0 3 0
  | 21 => d.c 0 3 1
  | 22 => d.c 0 3 2
  | 23 => d.c 0 3 3
  | 24 => d.c 0 3 4
  | 25 => d.c 0 3 5
  | 26 => d.c 0 3 6
  | 27 => d.c 0 3 7
  | 28 => d.c 0 3 8
  | 29 => d.c 0 3 9
  | 30 => d.c 0 4 1
  | 31 => d.c 0 4 2
  | 32 => d.c 0 4 3
  | 33 => d.c 0 4 4
  | 34 => d.c 0 4 5
  | 35 => d.c 0 4 6
  | 36 => d.c 0 4 7
  | 37 => d.c 0 4 8
  | 38 => d.c 1 2 0
  | 39 => d.c 1 2 1
  | 40 => d.c 1 2 2
  | 41 => d.c 1 2 3
  | 42 => d.c 1 2 4
  | 43 => d.c 1 2 5
  | 44 => d.c 1 2 6
  | 45 => d.c 1 2 7
  | 46 => d.c 1 2 8
  | 47 => d.c 1 2 9
  | 48 => d.c 1 3 0
  | 49 => d.c 1 3 1
  | 50 => d.c 1 3 2
  | 51 => d.c 1 3 3
  | 52 => d.c 1 3 4
  | 53 => d.c 1 3 5
  | 54 => d.c 1 3 6
  | 55 => d.c 1 3 7
  | 56 => d.c 1 3 8
  | 57 => d.c 1 3 9
  | 58 => d.c 1 4 1
  | 59 => d.c 1 4 2
  | 60 => d.c 1 4 3
  | 61 => d.c 1 4 4
  | 62 => d.c 1 4 5
  | 63 => d.c 1 4 6
  | 64 => d.c 1 4 7
  | 65 => d.c 1 4 8
  | 66 => d.c 2 3 0
  | 67 => d.c 2 3 1
  | 68 => d.c 2 3 2
  | 69 => d.c 2 3 3
  | 70 => d.c 2 3 4
  | 71 => d.c 2 3 5
  | 72 => d.c 2 3 6
  | 73 => d.c 2 3 7
  | 74 => d.c 2 3 8
  | 75 => d.c 2 3 9
  | 76 => d.c 2 4 1
  | 77 => d.c 2 4 2
  | 78 => d.c 2 4 3
  | 79 => d.c 2 4 4
  | 80 => d.c 2 4 5
  | 81 => d.c 2 4 6
  | 82 => d.c 2 4 7
  | 83 => d.c 2 4 8
  | 84 => d.c 3 4 0
  | 85 => d.c 3 4 1
  | 86 => d.c 3 4 2
  | 87 => d.c 3 4 3
  | 88 => d.c 3 4 4
  | 89 => d.c 3 4 5
  | 90 => d.c 3 4 6
  | 91 => d.c 3 4 7
  | 92 => d.c 3 4 8
  | 93 => d.c 3 4 9
  | 94 => d.p 0 1 1
  | 95 => d.p 0 1 2
  | 96 => d.p 0 1 3
  | 97 => d.p 0 1 4
  | 98 => d.p 0 1 5
  | 99 => d.p 0 1 6
  | 100 => d.p 0 1 7
  | 101 => d.p 0 1 8
  | 102 => d.p 0 1 9
  | 103 => d.p 0 2 1
  | 104 => d.p 0 2 2
  | 105 => d.p 0 2 3
  | 106 => d.p 0 2 4
  | 107 => d.p 0 2 5
  | 108 => d.p 0 2 6
  | 109 => d.p 0 2 7
  | 110 => d.p 0 2 8
  | 111 => d.p 0 2 9
  | 112 => d.p 0 3 1
  | 113 => d.p 0 3 2
  | 114 => d.p 0 3 3
  | 115 => d.p 0 3 4
  | 116 => d.p 0 3 5
  | 117 => d.p 0 3 6
  | 118 => d.p 0 3 7
  | 119 => d.p 0 3 8
  | 120 => d.p 0 3 9
  | 121 => d.p 0 4 1
  | 122 => d.p 0 4 2
  | 123 => d.p 0 4 3
  | 124 => d.p 0 4 4
  | 125 => d.p 0 4 5
  | 126 => d.p 0 4 6
  | 127 => d.p 0 4 7
  | 128 => d.p 0 4 8
  | 129 => d.p 0 4 9
  | 130 => d.p 1 2 0
  | 131 => d.p 1 2 1
  | 132 => d.p 1 2 10
  | 133 => d.p 1 2 2
  | 134 => d.p 1 2 3
  | 135 => d.p 1 2 4
  | 136 => d.p 1 2 5
  | 137 => d.p 1 2 6
  | 138 => d.p 1 2 7
  | 139 => d.p 1 2 8
  | 140 => d.p 1 2 9
  | 141 => d.p 1 3 1
  | 142 => d.p 1 3 2
  | 143 => d.p 1 3 3
  | 144 => d.p 1 3 4
  | 145 => d.p 1 3 5
  | 146 => d.p 1 3 6
  | 147 => d.p 1 3 7
  | 148 => d.p 1 3 8
  | 149 => d.p 1 3 9
  | 150 => d.p 1 4 1
  | 151 => d.p 1 4 2
  | 152 => d.p 1 4 3
  | 153 => d.p 1 4 4
  | 154 => d.p 1 4 5
  | 155 => d.p 1 4 6
  | 156 => d.p 1 4 7
  | 157 => d.p 1 4 8
  | 158 => d.p 1 4 9
  | 159 => d.p 2 3 0
  | 160 => d.p 2 3 1
  | 161 => d.p 2 3 10
  | 162 => d.p 2 3 2
  | 163 => d.p 2 3 3
  | 164 => d.p 2 3 4
  | 165 => d.p 2 3 5
  | 166 => d.p 2 3 6
  | 167 => d.p 2 3 7
  | 168 => d.p 2 3 8
  | 169 => d.p 2 3 9
  | 170 => d.p 2 4 1
  | 171 => d.p 2 4 2
  | 172 => d.p 2 4 3
  | 173 => d.p 2 4 4
  | 174 => d.p 2 4 5
  | 175 => d.p 2 4 6
  | 176 => d.p 2 4 7
  | 177 => d.p 2 4 8
  | 178 => d.p 2 4 9
  | 179 => d.p 3 4 0
  | 180 => d.p 3 4 1
  | 181 => d.p 3 4 10
  | 182 => d.p 3 4 2
  | 183 => d.p 3 4 3
  | 184 => d.p 3 4 4
  | 185 => d.p 3 4 5
  | 186 => d.p 3 4 6
  | 187 => d.p 3 4 7
  | 188 => d.p 3 4 8
  | 189 => d.p 3 4 9
  | _ => 0

set_option maxRecDepth 32000 in
private theorem fiveRunsImpossible (d : FiveRuns) : False := by
  apply incompatibleSamples d.value
  · exact d.after 0 1 0 (by decide)
  · exact d.before 0 1 1 (by decide)
  · exact d.after 0 1 1 (by decide)
  · exact d.before 0 1 2 (by decide)
  · exact d.after 0 1 2 (by decide)
  · exact d.before 0 1 3 (by decide)
  · exact d.after 0 1 3 (by decide)
  · exact d.before 0 1 4 (by decide)
  · exact d.after 0 1 4 (by decide)
  · exact d.before 0 1 5 (by decide)
  · exact d.after 0 1 5 (by decide)
  · exact d.before 0 1 6 (by decide)
  · exact d.after 0 1 6 (by decide)
  · exact d.before 0 1 7 (by decide)
  · exact d.after 0 1 7 (by decide)
  · exact d.before 0 1 8 (by decide)
  · exact d.after 0 1 8 (by decide)
  · exact d.before 0 1 9 (by decide)
  · exact d.after 0 2 0 (by decide)
  · exact d.before 0 2 1 (by decide)
  · exact d.after 0 2 1 (by decide)
  · exact d.before 0 2 2 (by decide)
  · exact d.after 0 2 2 (by decide)
  · exact d.before 0 2 3 (by decide)
  · exact d.after 0 2 3 (by decide)
  · exact d.before 0 2 4 (by decide)
  · exact d.after 0 2 4 (by decide)
  · exact d.before 0 2 5 (by decide)
  · exact d.after 0 2 5 (by decide)
  · exact d.before 0 2 6 (by decide)
  · exact d.after 0 2 6 (by decide)
  · exact d.before 0 2 7 (by decide)
  · exact d.after 0 2 7 (by decide)
  · exact d.before 0 2 8 (by decide)
  · exact d.after 0 2 8 (by decide)
  · exact d.before 0 2 9 (by decide)
  · exact d.after 0 3 0 (by decide)
  · exact d.before 0 3 1 (by decide)
  · exact d.after 0 3 1 (by decide)
  · exact d.before 0 3 2 (by decide)
  · exact d.after 0 3 2 (by decide)
  · exact d.before 0 3 3 (by decide)
  · exact d.after 0 3 3 (by decide)
  · exact d.before 0 3 4 (by decide)
  · exact d.after 0 3 4 (by decide)
  · exact d.before 0 3 5 (by decide)
  · exact d.after 0 3 5 (by decide)
  · exact d.before 0 3 6 (by decide)
  · exact d.after 0 3 6 (by decide)
  · exact d.before 0 3 7 (by decide)
  · exact d.after 0 3 7 (by decide)
  · exact d.before 0 3 8 (by decide)
  · exact d.after 0 3 8 (by decide)
  · exact d.before 0 3 9 (by decide)
  · exact d.before 0 4 1 (by decide)
  · exact d.after 0 4 1 (by decide)
  · exact d.before 0 4 2 (by decide)
  · exact d.after 0 4 2 (by decide)
  · exact d.before 0 4 3 (by decide)
  · exact d.after 0 4 3 (by decide)
  · exact d.before 0 4 4 (by decide)
  · exact d.after 0 4 4 (by decide)
  · exact d.before 0 4 5 (by decide)
  · exact d.after 0 4 5 (by decide)
  · exact d.before 0 4 6 (by decide)
  · exact d.after 0 4 6 (by decide)
  · exact d.before 0 4 7 (by decide)
  · exact d.after 0 4 7 (by decide)
  · exact d.before 0 4 8 (by decide)
  · exact d.after 0 4 8 (by decide)
  · exact d.before 1 2 0 (by decide)
  · exact d.after 1 2 0 (by decide)
  · exact d.before 1 2 1 (by decide)
  · exact d.after 1 2 1 (by decide)
  · exact d.before 1 2 2 (by decide)
  · exact d.after 1 2 2 (by decide)
  · exact d.before 1 2 3 (by decide)
  · exact d.after 1 2 3 (by decide)
  · exact d.before 1 2 4 (by decide)
  · exact d.after 1 2 4 (by decide)
  · exact d.before 1 2 5 (by decide)
  · exact d.after 1 2 5 (by decide)
  · exact d.before 1 2 6 (by decide)
  · exact d.after 1 2 6 (by decide)
  · exact d.before 1 2 7 (by decide)
  · exact d.after 1 2 7 (by decide)
  · exact d.before 1 2 8 (by decide)
  · exact d.after 1 2 8 (by decide)
  · exact d.before 1 2 9 (by decide)
  · exact d.after 1 2 9 (by decide)
  · exact d.after 1 3 0 (by decide)
  · exact d.before 1 3 1 (by decide)
  · exact d.after 1 3 1 (by decide)
  · exact d.before 1 3 2 (by decide)
  · exact d.after 1 3 2 (by decide)
  · exact d.before 1 3 3 (by decide)
  · exact d.after 1 3 3 (by decide)
  · exact d.before 1 3 4 (by decide)
  · exact d.after 1 3 4 (by decide)
  · exact d.before 1 3 5 (by decide)
  · exact d.after 1 3 5 (by decide)
  · exact d.before 1 3 6 (by decide)
  · exact d.after 1 3 6 (by decide)
  · exact d.before 1 3 7 (by decide)
  · exact d.after 1 3 7 (by decide)
  · exact d.before 1 3 8 (by decide)
  · exact d.after 1 3 8 (by decide)
  · exact d.before 1 3 9 (by decide)
  · exact d.before 1 4 1 (by decide)
  · exact d.after 1 4 1 (by decide)
  · exact d.before 1 4 2 (by decide)
  · exact d.after 1 4 2 (by decide)
  · exact d.before 1 4 3 (by decide)
  · exact d.after 1 4 3 (by decide)
  · exact d.before 1 4 4 (by decide)
  · exact d.after 1 4 4 (by decide)
  · exact d.before 1 4 5 (by decide)
  · exact d.after 1 4 5 (by decide)
  · exact d.before 1 4 6 (by decide)
  · exact d.after 1 4 6 (by decide)
  · exact d.before 1 4 7 (by decide)
  · exact d.after 1 4 7 (by decide)
  · exact d.before 1 4 8 (by decide)
  · exact d.after 1 4 8 (by decide)
  · exact d.before 2 3 0 (by decide)
  · exact d.after 2 3 0 (by decide)
  · exact d.before 2 3 1 (by decide)
  · exact d.after 2 3 1 (by decide)
  · exact d.before 2 3 2 (by decide)
  · exact d.after 2 3 2 (by decide)
  · exact d.before 2 3 3 (by decide)
  · exact d.after 2 3 3 (by decide)
  · exact d.before 2 3 4 (by decide)
  · exact d.after 2 3 4 (by decide)
  · exact d.before 2 3 5 (by decide)
  · exact d.after 2 3 5 (by decide)
  · exact d.before 2 3 6 (by decide)
  · exact d.after 2 3 6 (by decide)
  · exact d.before 2 3 7 (by decide)
  · exact d.after 2 3 7 (by decide)
  · exact d.before 2 3 8 (by decide)
  · exact d.after 2 3 8 (by decide)
  · exact d.before 2 3 9 (by decide)
  · exact d.after 2 3 9 (by decide)
  · exact d.before 2 4 1 (by decide)
  · exact d.after 2 4 1 (by decide)
  · exact d.before 2 4 2 (by decide)
  · exact d.after 2 4 2 (by decide)
  · exact d.before 2 4 3 (by decide)
  · exact d.after 2 4 3 (by decide)
  · exact d.before 2 4 4 (by decide)
  · exact d.after 2 4 4 (by decide)
  · exact d.before 2 4 5 (by decide)
  · exact d.after 2 4 5 (by decide)
  · exact d.before 2 4 6 (by decide)
  · exact d.after 2 4 6 (by decide)
  · exact d.before 2 4 7 (by decide)
  · exact d.after 2 4 7 (by decide)
  · exact d.before 2 4 8 (by decide)
  · exact d.after 2 4 8 (by decide)
  · exact d.before 3 4 0 (by decide)
  · exact d.after 3 4 0 (by decide)
  · exact d.before 3 4 1 (by decide)
  · exact d.after 3 4 1 (by decide)
  · exact d.before 3 4 2 (by decide)
  · exact d.after 3 4 2 (by decide)
  · exact d.before 3 4 3 (by decide)
  · exact d.after 3 4 3 (by decide)
  · exact d.before 3 4 4 (by decide)
  · exact d.after 3 4 4 (by decide)
  · exact d.before 3 4 5 (by decide)
  · exact d.after 3 4 5 (by decide)
  · exact d.before 3 4 6 (by decide)
  · exact d.after 3 4 6 (by decide)
  · exact d.before 3 4 7 (by decide)
  · exact d.after 3 4 7 (by decide)
  · exact d.before 3 4 8 (by decide)
  · exact d.after 3 4 8 (by decide)
  · exact d.before 3 4 9 (by decide)
  · exact d.after 3 4 9 (by decide)
  · exact d.left 0 2 0 1 2 (by decide) (by decide) (by decide)
  · exact d.left 0 2 0 1 8 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 1 2 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 1 8 (by decide) (by decide) (by decide)
  · exact d.left 0 4 0 1 4 (by decide) (by decide) (by decide)
  · exact d.right 1 2 0 1 0 (by decide) (by decide) (by decide)
  · exact d.right 1 2 0 1 10 (by decide) (by decide) (by decide)
  · exact d.right 1 4 0 1 4 (by decide) (by decide) (by decide)
  · exact d.right 1 4 0 1 6 (by decide) (by decide) (by decide)
  · exact d.left 0 1 0 2 2 (by decide) (by decide) (by decide)
  · exact d.left 0 1 0 2 8 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 2 2 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 2 4 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 2 6 (by decide) (by decide) (by decide)
  · exact d.left 0 3 0 2 8 (by decide) (by decide) (by decide)
  · exact d.right 2 3 0 2 0 (by decide) (by decide) (by decide)
  · exact d.right 2 3 0 2 10 (by decide) (by decide) (by decide)
  · exact d.right 2 4 0 2 4 (by decide) (by decide) (by decide)
  · exact d.right 2 4 0 2 6 (by decide) (by decide) (by decide)
  · exact d.left 0 1 0 3 2 (by decide) (by decide) (by decide)
  · exact d.left 0 1 0 3 8 (by decide) (by decide) (by decide)
  · exact d.left 0 4 0 3 4 (by decide) (by decide) (by decide)
  · exact d.left 0 4 0 3 6 (by decide) (by decide) (by decide)
  · exact d.right 3 4 0 3 0 (by decide) (by decide) (by decide)
  · exact d.right 3 4 0 3 4 (by decide) (by decide) (by decide)
  · exact d.right 3 4 0 3 6 (by decide) (by decide) (by decide)
  · exact d.right 3 4 0 3 10 (by decide) (by decide) (by decide)
  · exact d.left 0 1 1 2 3 (by decide) (by decide) (by decide)
  · exact d.left 0 1 1 2 7 (by decide) (by decide) (by decide)
  · exact d.left 1 3 1 2 2 (by decide) (by decide) (by decide)
  · exact d.left 1 3 1 2 8 (by decide) (by decide) (by decide)
  · exact d.right 2 3 1 2 0 (by decide) (by decide) (by decide)
  · exact d.right 2 3 1 2 4 (by decide) (by decide) (by decide)
  · exact d.right 2 3 1 2 6 (by decide) (by decide) (by decide)
  · exact d.right 2 3 1 2 10 (by decide) (by decide) (by decide)
  · exact d.right 2 4 1 2 4 (by decide) (by decide) (by decide)
  · exact d.right 2 4 1 2 6 (by decide) (by decide) (by decide)
  · exact d.left 0 1 1 3 3 (by decide) (by decide) (by decide)
  · exact d.left 0 1 1 3 7 (by decide) (by decide) (by decide)
  · exact d.left 1 4 1 3 4 (by decide) (by decide) (by decide)
  · exact d.left 1 4 1 3 6 (by decide) (by decide) (by decide)
  · exact d.right 3 4 1 3 0 (by decide) (by decide) (by decide)
  · exact d.right 3 4 1 3 4 (by decide) (by decide) (by decide)
  · exact d.right 3 4 1 3 6 (by decide) (by decide) (by decide)
  · exact d.right 3 4 1 3 10 (by decide) (by decide) (by decide)
  · exact d.left 0 2 2 3 3 (by decide) (by decide) (by decide)
  · exact d.left 0 2 2 3 7 (by decide) (by decide) (by decide)
  · exact d.left 2 4 2 3 4 (by decide) (by decide) (by decide)
  · exact d.left 2 4 2 3 6 (by decide) (by decide) (by decide)
  · exact d.right 0 3 2 3 5 (by decide) (by decide) (by decide)
  · exact d.right 1 3 2 3 3 (by decide) (by decide) (by decide)
  · exact d.right 1 3 2 3 7 (by decide) (by decide) (by decide)
  · exact d.right 3 4 2 3 0 (by decide) (by decide) (by decide)
  · exact d.right 3 4 2 3 4 (by decide) (by decide) (by decide)
  · exact d.right 3 4 2 3 6 (by decide) (by decide) (by decide)
  · exact d.right 3 4 2 3 10 (by decide) (by decide) (by decide)
  · exact d.left 0 3 3 4 3 (by decide) (by decide) (by decide)
  · exact d.left 0 3 3 4 7 (by decide) (by decide) (by decide)
  · exact d.left 1 3 3 4 3 (by decide) (by decide) (by decide)
  · exact d.left 1 3 3 4 7 (by decide) (by decide) (by decide)
  · exact d.right 0 4 3 4 1 (by decide) (by decide) (by decide)
  · exact d.right 0 4 3 4 5 (by decide) (by decide) (by decide)
  · exact d.right 0 4 3 4 9 (by decide) (by decide) (by decide)
  · exact d.right 1 4 3 4 1 (by decide) (by decide) (by decide)
  · exact d.right 1 4 3 4 5 (by decide) (by decide) (by decide)
  · exact d.right 1 4 3 4 9 (by decide) (by decide) (by decide)
  · exact d.right 2 4 3 4 1 (by decide) (by decide) (by decide)
  · exact d.right 2 4 3 4 5 (by decide) (by decide) (by decide)
  · exact d.right 2 4 3 4 9 (by decide) (by decide) (by decide)
/-- No five vertices can realize the marked interaction pattern in every pair. -/
theorem markedPatternGraph_cliqueFree {V : Type*} (first : V → ℕ) (coord box : V → Set ℕ) :
    (markedPatternGraph first coord box).CliqueFree 5 := by
  classical
  intro s hs
  have hinj : Set.InjOn first (s : Set V) := by
    intro x hx y hy he
    by_contra hxy
    have ha := hs.isClique hx hy hxy
    rcases ha.2 with h | h
    · exact h.1.ne he
    · exact h.1.ne he.symm
  let t := s.image first
  have hcard : t.card = 5 := (Finset.card_image_of_injOn hinj).trans hs.card_eq
  let ord := t.orderEmbOfFin hcard
  have hm (i : Fin 5) : ∃ x ∈ s, first x = ord i :=
    Finset.mem_image.mp (t.orderEmbOfFin_mem hcard i)
  choose v hv ho using hm
  apply fiveRunsImpossible
  apply (runsOfFive coord box v ?_).some
  intro i j hij
  have hlt : first (v i) < first (v j) := by simpa only [ho] using ord.strictMono hij
  have hne : v i ≠ v j := fun eq => hlt.ne (congrArg first eq)
  rcases (hs.isClique (hv i) (hv j) hne).2 with h | h
  · exact h.2
  · exact (hlt.asymm h.1).elim

/- ## The positive relation below the target and at a fixed outer length -/

/-- Select one point from every row of a countable lexicographic product, avoiding edges to
previously selected points. At each stage only finitely many previously selected points matter. -/
private theorem exists_independent_transversal {A B : Type} [LinearOrder A] [LinearOrder B]
    [Countable A] [Nonempty A]
    (G : SimpleGraph (A ×ₗ B))
    (h : ∀ (a : A) (S : Finset (A ×ₗ B)), ∃ b : B, ∀ v ∈ S, ¬G.Adj v (toLex (a, b))) :
    ∃ e : A ↪o (A ×ₗ B), ∀ a b, ¬G.Adj (e a) (e b) := by
  classical
  obtain ⟨code, hc⟩ := exists_injective_nat A
  let row := Function.invFun code
  have hrow : ∀ a, row (code a) = a := Function.leftInverse_invFun hc
  let pick (n : ℕ) (prev : ∀ m, m < n → B) : B :=
    (h (row n) (Finset.univ.image fun i : Fin n => toLex (row i, prev i i.isLt))).choose
  let val (n : ℕ) : B := Nat.strongRecOn n pick
  have avoids {m n : ℕ} (hm : m < n) :
      ¬G.Adj (toLex (row m, val m)) (toLex (row n, val n)) := by
    have hn : val n = pick n (fun j _ => val j) := Nat.strongRecOn_eq pick n
    rw [hn]
    apply (h (row n) _).choose_spec
    exact Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  let f (a : A) : A ×ₗ B := toLex (a, val (code a))
  have hf : StrictMono f := fun _ _ hab => Prod.Lex.left _ _ hab
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun a b => ?_⟩
  change ¬G.Adj (f a) (f b)
  rcases lt_trichotomy (code a) (code b) with hab | hab | hab
  · simpa only [hrow, f] using avoids hab
  · rw [hc hab]
    exact G.loopless.irrefl _
  · have hba : ¬G.Adj (f b) (f a) := by simpa only [hrow, f] using avoids hab
    exact fun hadj => hba hadj.symm

/-- The triangle case of the Erdős–Milner block argument. If finitely many neighborhoods
cover a row, one neighborhood contains a monochromatic copy of that row. Otherwise all rows
supply representatives for a single independent transversal. -/
theorem independent_in_lex_square {A : Type} [LinearOrder A] [Countable A] [Nonempty A]
    (hA : VertexIndivisible A) (G : SimpleGraph (A ×ₗ A)) (hG : G.CliqueFree 3) :
    ∃ e : A ↪o (A ×ₗ A), ∀ a b, ¬G.Adj (e a) (e b) := by
  classical
  by_cases h : ∀ (a : A) (S : Finset (A ×ₗ A)), ∃ b : A, ∀ v ∈ S, ¬G.Adj v (toLex (a, b))
  · exact exists_independent_transversal G h
  push Not at h
  obtain ⟨a, S, hc⟩ := h
  choose v hv hvAdj using hc
  let color (b : A) : S := ⟨v b, hv b⟩
  obtain ⟨e, w, he⟩ := hA color
  let f (b : A) : A ×ₗ A := toLex (a, e b)
  have hf : StrictMono f := fun _ _ hb => Prod.Lex.right _ (e.strictMono hb)
  have hmem (b : A) : f b ∈ G.neighborSet w := by
    have he' : v (e b) = w.val := congrArg Subtype.val (he b)
    exact he' ▸ hvAdj (e b)
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun b c hbc => ?_⟩
  exact G.isIndepSet_neighborSet_of_triangleFree hG w (hmem b) (hmem c) hbc.ne hbc

open Filter

def IsFinInitial (s t : Finset ℕ) : Prop :=
  s ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x < y

/-- The ultrafilter fusion step. A property holding for almost every next natural number
after each finite set can hold for all successive choices from a single infinite set. -/
private theorem fuse_finite_choices (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop)
    (K : Set ℕ) (hK : K ∈ U) (P : Finset ℕ → ℕ → Prop)
    (hP : ∀ s, ∀ᶠ x in U, P s x) :
    ∃ H ⊆ K, H.Infinite ∧ ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ H → ∀ x ∈ H,
      (∀ y ∈ s, y < x) → P s x := by
  classical
  have pick (s : Finset ℕ) : ∃ x ∈ K, (∀ y ∈ s, y < x) ∧ ∀ t ⊆ s, P t x := by
    have hp := (eventually_all_finset s.powerset).mpr (fun t _ => hP t)
    have hlarge := (eventually_all_finset s).mpr (fun y _ =>
      (eventually_gt_atTop y).filter_mono hU)
    exact (Filter.Eventually.and hK (hlarge.and hp)).exists.imp (by
      rintro x ⟨hx, hl, hprop⟩
      exact ⟨hx, hl, fun t ht => hprop t (Finset.mem_powerset.mpr ht)⟩)
  let hist (n : ℕ) (p : ∀ m, m < n → ℕ) := Finset.univ.image (fun i : Fin n => p i i.isLt)
  let next (n : ℕ) (p : ∀ m, m < n → ℕ) : ℕ := (pick (hist n p)).choose
  let f (n : ℕ) : ℕ := Nat.strongRecOn n next
  have hspec (n : ℕ) : f n ∈ K ∧
      (∀ y ∈ hist n (fun j _ => f j), y < f n) ∧
      ∀ t ⊆ hist n (fun j _ => f j), P t (f n) := by
    have h1 := (pick (hist n (fun j _ => f j))).choose_spec
    have hfn : f n = next n (fun j _ => f j) := Nat.strongRecOn_eq next n
    simpa only [hfn, next] using h1
  have hmem {m n : ℕ} (hm : m < n) : f m ∈ hist n (fun j _ => f j) :=
    Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  have hf : StrictMono f := fun _ n hm => (hspec n).2.1 _ (hmem hm)
  refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hf.injective, ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (hspec n).1
  · rintro s hs _ ⟨n,rfl⟩ hlt
    apply (hspec n).2.2
    intro y hy
    obtain ⟨m, rfl⟩ := hs hy
    exact hmem (hf.lt_iff_lt.mp (hlt _ hy))


/-- A countable position in the partition game. The architect chooses a natural-coded
plan. The builder chooses a legal finite set from a thin family and passes to its successor. -/
inductive PartitionMove
  | finished (architectWins : Bool)
  | architect (next : ℕ → ℕ)
  | builder (moves : Set (Finset ℕ)) (next : Finset ℕ → ℕ)

/-- Simultaneous stabilization for countably many finite-set moves. For each position
one cutoff is sufficient for the entire next builder move. -/
private theorem fuse_positions (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop)
    (K : Set ℕ) (hK : K ∈ U) (P : ℕ → Finset ℕ → ℕ → Prop)
    (hP : ∀ i s, ∀ᶠ x in U, P i s x) :
    ∃ H ⊆ K, H.Infinite ∧ ∃ bound : ℕ → ℕ, ∀ i (s : Finset ℕ),
      (↑s : Set ℕ) ⊆ H → ∀ x ∈ H, bound i < x → (∀ y ∈ s, y < x) → P i s x := by
  classical
  let Q (t : Finset ℕ) (x : ℕ) :=
    ∀ a ∈ t, ∀ i ∈ Finset.range (a+1), ∀ s ∈ t.powerset, P i s x
  have hQ (t : Finset ℕ) : ∀ᶠ x in U, Q t x :=
    (eventually_all_finset t).mpr fun a _ => (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun s _ => hP i s
  obtain ⟨H, hHK, hH, step⟩ := fuse_finite_choices U hU K hK Q hQ
  choose bound hb hlarge using hH.exists_gt
  refine ⟨H, hHK, hH, bound, fun i s hs x hx hl hxs => ?_⟩
  have hsubset : (↑(insert (bound i) s) : Set ℕ) ⊆ H := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hb i
    · exact hs hy
  have hbelow (y : ℕ) (hy : y ∈ insert (bound i) s) : y < x := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hl
    · exact hxs _ hy
  exact step (insert (bound i) s) hsubset x hx hbelow (bound i) (Finset.mem_insert_self ..) i
    (Finset.mem_range.mpr (by have := hlarge i; omega)) s
    (Finset.mem_powerset.mpr (Finset.subset_insert ..))

/-- Uniformization of the architect–builder game, with one set of moves for all positions.
At an architect position, a winning successor can be chosen whenever the position is winning.
At a builder position, every sufficiently high legal move has precisely the current outcome.
In a game terminating on every play these local rules determine the winner. -/
theorem partition_game_uniformization (move : ℕ → PartitionMove)
    (thin : ∀ i F next, move i = .builder F next →
      ∀ s ∈ F, ∀ t ∈ F, IsFinInitial s t → s = t)
    (K : Set ℕ) (hK : K.Infinite) :
    ∃ H ⊆ K, H.Infinite ∧ ∃ (bound : ℕ → ℕ) (winning : Set ℕ), ∀ i,
      match move i with
      | .finished c => i ∈ winning ↔ c = true
      | .architect next => i ∈ winning ↔ ∃ a, next a ∈ winning
      | .builder F next => ∀ t ∈ F, (↑t : Set ℕ) ⊆ H → (∀ x ∈ t, bound i < x) →
          (i ∈ winning ↔ next t ∈ winning) := by
  classical
  let l := cofinite ⊓ Filter.principal K
  let instLocalAuto2 : l.NeBot := hK.cofinite_inf_principal_neBot
  let U := Ultrafilter.of l
  have htop : U.toFilter ≤ atTop := (Ultrafilter.of_le l).trans
    (inf_le_left.trans_eq Nat.cofinite_eq_atTop)
  have hk : K ∈ U := ((Ultrafilter.of_le l).trans inf_le_right) (Filter.mem_principal_self K)
  let op (X : Set (ℕ × Finset ℕ)) (j : ℕ × Finset ℕ) : Prop :=
    match move j.1 with
    | .finished c => c = true
    | .architect next => ∃ a, (next a, ∅) ∈ X
    | .builder F next => if j.2 ∈ F then (next j.2, ∅) ∈ X
      else ∀ᶠ x in U, (j.1, insert x j.2) ∈ X
  let T : Set (ℕ × Finset ℕ) →o Set (ℕ × Finset ℕ) :=
    { toFun := fun X => {j | op X j}
      monotone' := by
        intro X Y h ⟨i,s⟩ hx
        change op Y (i,s)
        change op X (i,s) at hx
        cases he : move i with
        | finished c => simpa only [op, he] using hx
        | architect next =>
          simp only [op, he] at hx ⊢
          exact hx.imp fun _ ha => h ha
        | builder F next =>
          simp only [op, he] at hx ⊢
          by_cases hs : s ∈ F
          · simp only [ite_eq_left hs] at hx ⊢
            exact h hx
          · simp only [ite_eq_right hs] at hx ⊢
            exact hx.mono fun _ ha => h ha }
  let good := T.gfp
  have fix (i : ℕ) (s : Finset ℕ) : (i,s) ∈ good ↔ op good (i,s) := by
    change (i,s) ∈ T.gfp ↔ (i,s) ∈ T T.gfp
    rw [T.map_gfp]
  let P (i : ℕ) (s : Finset ℕ) (x : ℕ) : Prop :=
    match move i with
    | .builder F _ => s ∉ F → ((i,insert x s) ∈ good ↔ (i,s) ∈ good)
    | _ => True
  have hp (i : ℕ) (s : Finset ℕ) : ∀ᶠ x in U, P i s x := by
    cases hm : move i with
    | finished c => simp [P, hm]
    | architect next => simp [P, hm]
    | builder F next =>
      simp only [P, hm]
      by_cases hs : s ∈ F
      · exact .of_forall fun _ hn => (hn hs).elim
      have he : (i,s) ∈ good ↔ ∀ᶠ x in U, (i,insert x s) ∈ good := by
        simpa only [op, hm, ite_eq_right hs] using fix i s
      by_cases hg : (i,s) ∈ good
      · exact (he.mp hg).mono fun _ hx _ => iff_of_true hx hg
      · have hn : ∀ᶠ x in U, (i,insert x s) ∉ good := Ultrafilter.eventually_not.mpr (hg ∘ he.mpr)
        exact hn.mono fun _ hx _ => iff_of_false hx hg
  obtain ⟨H, hHK, hH, bound, step⟩ := fuse_positions U htop K hk P hp
  refine ⟨H, hHK, hH, bound, {i | (i,∅) ∈ good}, fun i => ?_⟩
  cases hm : move i with
  | finished c => simpa only [Set.mem_ofPred_eq, op, hm] using fix i ∅
  | architect next => simpa only [Set.mem_ofPred_eq, op, hm] using fix i ∅
  | builder F next =>
    intro t ht hsub hhigh
    have constancy (s : Finset ℕ) (hs : IsFinInitial s t) :
        (i,s) ∈ good ↔ (i,∅) ∈ good := by
      induction s using Finset.induction_on_max with
      | empty => rfl
      | insert a s ha ih =>
        have hast : a ∈ t := hs.1 (Finset.mem_insert_self ..)
        have hss : s ⊆ t := fun x hx => hs.1 (Finset.mem_insert_of_mem hx)
        have hst : IsFinInitial s t := by
          refine ⟨hss, fun x hx y hy hnot => ?_⟩
          by_cases hya : y = a
          · exact hya ▸ ha x hx
          · exact hs.2 x (Finset.mem_insert_of_mem hx) y hy (by simpa [hya] using hnot)
        have hnot : s ∉ F := by
          intro hsf
          have hEq := thin i F next hm s hsf t ht hst
          have : a ∈ s := hEq ▸ hast
          exact (ha a this).false
        have hv := step i s (fun _ hx => hsub (hss hx)) a (hsub hast) (hhigh a hast) ha
        simp only [P, hm] at hv
        exact (hv hnot).trans (ih hst)
    have hself : IsFinInitial t t := ⟨fun _ h => h, fun _ _ _ h hnot => (hnot h).elim⟩
    refine (constancy t hself).symm.trans ?_
    simpa only [Set.mem_ofPred_eq, op, hm, ite_eq_left ht] using fix i t


/-- A completed play of the uniformized game. `allowed` can specify the architect's
strategy, or allow every move when asserting the builder wins against every strategy. -/
inductive CompletedPlay (move : ℕ → PartitionMove) (H : Set ℕ) (bound : ℕ → ℕ)
    (allowed : ℕ → ℕ → Prop) : ℕ → Bool → Prop
  | finish {i c} (h : move i = .finished c) : CompletedPlay move H bound allowed i c
  | plan {i a c next} (h : move i = .architect next) (ha : allowed i a)
      (run : CompletedPlay move H bound allowed (next a) c) : CompletedPlay move H bound allowed i c
  | build {i c F next s} (h : move i = .builder F next) (hs : s ∈ F)
      (hH : (↑s : Set ℕ) ⊆ H) (hb : ∀ x ∈ s, bound i < x)
      (run : CompletedPlay move H bound allowed (next s) c) : CompletedPlay move H bound allowed i c

/-- The strategy dichotomy for countably coded, terminating games with thin builder moves.
The cutoff at a position applies to every member of the finite move chosen there. -/
theorem partition_game_dichotomy (move : ℕ → PartitionMove)
    (thin : ∀ i F next, move i = .builder F next →
      ∀ s ∈ F, ∀ t ∈ F, IsFinInitial s t → s = t)
    (K : Set ℕ) (hK : K.Infinite) (root : ℕ) :
    ∃ H ⊆ K, H.Infinite ∧ ∃ bound : ℕ → ℕ,
      (∃ strat : ℕ → ℕ, ∀ c, CompletedPlay move H bound (fun i a => a = strat i) root c → c = true)
        ∨
      (∀ c, CompletedPlay move H bound (fun _ _ => True) root c → c = false) := by
  classical
  obtain ⟨H, hk, hH, b, W, hw⟩ := partition_game_uniformization move thin K hK
  refine ⟨H, hk, hH, b, ?_⟩
  by_cases hr : root ∈ W
  · left
    let strat (i : ℕ) := match move i with
      | .architect next => if hi : ∃ a, next a ∈ W then hi.choose else 0
      | _ => 0
    have policy (i : ℕ) (next : ℕ → ℕ) (hm : move i = .architect next) (hi : i ∈ W) :
        next (strat i) ∈ W := by
      have h : ∃ a, next a ∈ W := (by simpa only [hm] using hw i : i ∈ W ↔ _).mp hi
      simpa [strat, hm, h] using h.choose_spec
    refine ⟨strat, fun c run => ?_⟩
    induction run with
    | @finish i c h => exact (by simpa only [h] using hw i : i ∈ W ↔ c = true).mp hr
    | plan h ha _ ih => exact ih (ha ▸ policy _ _ h hr)
    | @build i _ _ _ _ h hs hsub hb _ ih =>
      have step := hw i
      rw [h] at step
      exact ih ((step _ hs hsub hb).mp hr)
  · right
    intro c run
    induction run with
    | @finish i c h =>
      have hnot : c ≠ true := fun hc => hr ((by simpa only [h] using hw i : i ∈ W ↔ c = true).mpr
        hc)
      exact Bool.eq_false_iff.mpr hnot
    | @plan i _ _ _ h _ _ ih =>
      apply ih
      intro hm
      apply hr
      have step := hw i
      rw [h] at step
      exact step.mpr ⟨_, hm⟩
    | @build i _ _ _ _ h hs hsub hb _ ih =>
      have step := hw i
      rw [h] at step
      exact ih (hr ∘ (step _ hs hsub hb).mpr)


/-- One infinite set simultaneously stabilizes countably many thin-family colorings. The
threshold for a family may depend on its index, but never on the finite move chosen. -/
private theorem exists_growing_lengths {P : ℕ → ℕ → Prop}
    (h : ∀ n b, ∃ j > b, P n j) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, P n (k n) := by
  classical
  choose next hn hp using h
  let k : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev => next (n+1) prev)
  refine ⟨k, strictMono_nat_of_lt_succ (fun n => hn (n+1) (k n)), ?_⟩
  rintro (_|n)
  · exact hp 0 0
  · exact hp (n+1) (k n)

/-- Completion of the red-copy branch. A full subset on which all pairs from distinct
lengths are independent already contains a full independent suborder, even if individual
lengths have edges. This is the β = 2 version of the final block extraction in §10.7
of Hajnal and Larson. -/
theorem independentCopy_of_independent_global_pairs (G : SimpleGraph Model) (hG : G.CliqueFree 3)
    (S : Set Model) (hS : typeLT S = target)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, x.1 ≠ y.1 → ¬ G.Adj x y) : IndependentCopy G := by
  classical
  let A := Words ℕ
  let instLocalAuto3 : Nonempty A := ⟨⟨0, ()⟩⟩
  let instLocalAuto4 : Countable A := inferInstanceAs (Countable (Σ n, Tuple ℕ n))
  have hw : typeLT A = ω ^ (ω : Ordinal.{0}) := by
    rw [show typeLT A = typeLT (Words ℕ) from rfl, type_words, type_nat_lt]
    simpa only [type_nat_lt] using (one_lt_omega0 : (1 : Ordinal.{0}) < ω)
  obtain ⟨k, hk, hlarge⟩ := exists_growing_lengths
    (P := fun n l => (ω ^ (ω : Ordinal.{0}))^(n+n) ≤ typeLT (lengthFiber S l))
    (fun n b => exists_large_outer_length S hS (n+n) b)
  have hbig (n : ℕ) : (typeLT A)^(n+n) ≤ typeLT (lengthFiber S (k n)) := by
    rw [hw]
    exact hlarge n
  have hrow (n : ℕ) : ∃ f : Tuple A n ↪o Tuple A (k n),
      (∀ t, (⟨k n, f t⟩ : Model) ∈ S) ∧
      (∀ t u, ¬ G.Adj ⟨k n, f t⟩ ⟨k n, f u⟩) := by
    let T := Tuple A n
    have hsq : typeLT (T ×ₗ T) ≤ typeLT (lengthFiber S (k n)) := by
      change type (Prod.Lex (· < · : T → T → Prop) (· < · : T → T → Prop)) ≤ _
      rw [type_prod_lex]
      change (typeLT (Tuple A n)) * (typeLT (Tuple A n)) ≤ _
      rw [type_tuple, ← pow_add]
      exact hbig n
    let g := (type_le_iff'.mp hsq).some.orderEmbeddingOfLTEmbedding
    let i (z : T ×ₗ T) : Model := ⟨k n, (g z).val⟩
    have hi : Function.Injective i := by
      intro x y heq
      exact g.injective (Subtype.ext (eq_of_heq (Sigma.mk.inj heq).2))
    let H := G.comap i
    have eg : H ↪g G := ⟨⟨i, hi⟩, Iff.rfl⟩
    obtain ⟨f, hf⟩ := independent_in_lex_square (innerWordsIndivisible.tuple n) H
      (hG.comap eg.isContained)
    exact ⟨(f.trans g).trans (OrderEmbedding.subtype _), fun t => (g (f t)).property, hf⟩
  choose f hf_mem hf_free using hrow
  let e := liftWordBlocks k hk f
  refine ⟨e, ?_⟩
  rintro ⟨n,t⟩ ⟨m,u⟩
  by_cases eq : n = m
  · subst m
    exact hf_free n t u
  · exact hcross _ (hf_mem n t) _ (hf_mem m u) (fun h => eq (hk.injective h))

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- A move of the tree game: an architect natural number or a builder finite set. -/
abbrev Mv := ℕ ⊕ Finset ℕ

/-- A position of the tree game is the list of moves made so far. -/
abbrev Hist := List Mv

/-- The kind of a position: finished with a result, architect to move, or builder to move
with a set of prescribed cardinality. -/
inductive Kind
  | done (c : Bool)
  | arch
  | build (k : ℕ)

/-- Positions reachable when the builder plays inside `H` above the bound of each position. -/
inductive Run (kind : Hist → Kind) (H : Set ℕ) (bound : Hist → ℕ)
    (allowed : Hist → ℕ → Prop) : Hist → Prop
  | nil : Run kind H bound allowed []
  | arch {h : Hist} {a : ℕ} : Run kind H bound allowed h → kind h = .arch → allowed h a →
      Run kind H bound allowed (h ++ [Sum.inl a])
  | build {h : Hist} {k : ℕ} {t : Finset ℕ} : Run kind H bound allowed h →
      kind h = .build k → t.card = k → (↑t : Set ℕ) ⊆ H → (∀ x ∈ t, bound h < x) →
      Run kind H bound allowed (h ++ [Sum.inr t])

/-- The strategy dichotomy for games given by a kind function on move lists. -/
theorem hist_dichotomy (kind : Hist → Kind) (K : Set ℕ) (hK : K.Infinite) :
    ∃ H ⊆ K, H.Infinite ∧ ∃ bound : Hist → ℕ,
      (∃ σ : Hist → ℕ, ∀ h c, Run kind H bound (fun h a => a = σ h) h →
        kind h = .done c → c = true) ∨
      (∀ h c, Run kind H bound (fun _ _ => True) h → kind h = .done c → c = false) := by
  classical
  obtain ⟨code, hc⟩ := exists_injective_nat Hist
  let dec := Function.invFun code
  have hdec : ∀ h, dec (code h) = h := Function.leftInverse_invFun hc
  let move : ℕ → PartitionMove := fun i =>
    match kind (dec i) with
    | .done c => .finished c
    | .arch => .architect (fun a => code (dec i ++ [Sum.inl a]))
    | .build k => .builder {t | t.card = k} (fun t => code (dec i ++ [Sum.inr t]))
  have mdone : ∀ h c, kind h = .done c → move (code h) = .finished c := by
    intro h c hk
    simp only [move, hdec, hk]
  have march : ∀ h, kind h = .arch →
      move (code h) = .architect (fun a => code (h ++ [Sum.inl a])) := by
    intro h hk
    simp only [move, hdec, hk]
  have mbuild : ∀ h k, kind h = .build k →
      move (code h) = .builder {t | t.card = k} (fun t => code (h ++ [Sum.inr t])) := by
    intro h k hk
    simp only [move, hdec, hk]
  have thin : ∀ i F next, move i = .builder F next →
      ∀ s ∈ F, ∀ t ∈ F, IsFinInitial s t → s = t := by
    intro i F next hm s hs t ht hst
    cases hk : kind (dec i) with
    | done c => simp [move, hk] at hm
    | arch => simp [move, hk] at hm
    | build k =>
      simp only [move, hk, PartitionMove.builder.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact Finset.eq_of_subset_of_card_le hst.1 (le_of_eq (ht.trans hs.symm))
  obtain ⟨H, hHK, hH, bound, hd⟩ := partition_game_dichotomy move thin K hK (code [])
  refine ⟨H, hHK, hH, fun h => bound (code h), ?_⟩
  have lift : ∀ (allowedN : ℕ → ℕ → Prop) (allowed : Hist → ℕ → Prop),
      (∀ h a, allowed h a → allowedN (code h) a) →
      ∀ h, Run kind H (fun h => bound (code h)) allowed h →
      ∀ c, CompletedPlay move H bound allowedN (code h) c →
        CompletedPlay move H bound allowedN (code []) c := by
    intro allowedN allowed hal h hr
    induction hr with
    | nil => exact fun c hc => hc
    | arch _ hk ha ih =>
      intro c hcp
      exact ih c (CompletedPlay.plan (march _ hk) (hal _ _ ha) hcp)
    | build _ hk hcard hsub hb ih =>
      intro c hcp
      exact ih c (CompletedPlay.build (mbuild _ _ hk) hcard hsub hb hcp)
  rcases hd with ⟨strat, hs⟩ | hb
  · left
    refine ⟨fun h => strat (code h), fun h c hr hk => ?_⟩
    exact hs c (lift (fun i a => a = strat i) _ (fun _ _ ha => ha) h hr c
      (CompletedPlay.finish (mdone h c hk)))
  · right
    intro h c hr hk
    exact hb c (lift (fun _ _ => True) _ (fun _ _ _ => trivial) h hr c
      (CompletedPlay.finish (mdone h c hk)))

/-- Level-`j` positions: every builder label is `ν i` for some `i < j`, played when the
position was already a level-`i` position, and architect moves come from `al`. -/
inductive Lvl (kind : Hist → Kind) (al : ℕ → Hist → Set ℕ) (ν : ℕ → ℕ) : ℕ → Hist → Prop
  | nil (j : ℕ) : Lvl kind al ν j []
  | arch {j : ℕ} {h : Hist} {a : ℕ} : Lvl kind al ν j h → kind h = .arch → a ∈ al j h →
      Lvl kind al ν j (h ++ [Sum.inl a])
  | build {j : ℕ} {h : Hist} {k : ℕ} (I : Finset ℕ) : Lvl kind al ν j h →
      kind h = .build k → (I.image ν).card = k → (∀ i ∈ I, i < j) →
      (∀ i ∈ I, Lvl kind al ν i h) → Lvl kind al ν j (h ++ [Sum.inr (I.image ν)])

section Levels

variable {kind : Hist → Kind} {al : ℕ → Hist → Set ℕ}

theorem Lvl.mono {ν : ℕ → ℕ} (almono : ∀ j j' h, j ≤ j' → al j h ⊆ al j' h) {j j' : ℕ} {h : Hist}
    (hl : Lvl kind al ν j h) (hj : j ≤ j') : Lvl kind al ν j' h := by
  induction hl generalizing j' with
  | nil j => exact Lvl.nil _
  | arch _ hk ha ih => exact Lvl.arch (ih hj) hk (almono _ _ _ hj ha)
  | build I _ hk hc hlt hl' ih _ =>
    exact Lvl.build I (ih hj) hk hc (fun i hi => (hlt i hi).trans_le hj) hl'

theorem Lvl.congr {ν ν' : ℕ → ℕ} {j : ℕ} {h : Hist} (hl : Lvl kind al ν j h)
    (hν : ∀ i < j, ν i = ν' i) : Lvl kind al ν' j h := by
  induction hl with
  | nil j => exact Lvl.nil _
  | arch _ hk ha ih => exact Lvl.arch (ih hν) hk ha
  | build I _ hk hc hlt _ ih ih' =>
    have himg : I.image ν = I.image ν' := Finset.image_congr (fun i hi => hν i (hlt i hi))
    rw [himg]
    exact Lvl.build I (ih hν) hk (himg ▸ hc) hlt
      (fun i hi => ih' i hi (fun i' hi' => hν i' (hi'.trans (hlt i hi))))

theorem Lvl.run {ν : ℕ → ℕ} {H : Set ℕ} {bound : Hist → ℕ} {allowed : Hist → ℕ → Prop}
    (hνH : ∀ i, ν i ∈ H) (hb : ∀ j h, Lvl kind al ν j h → bound h < ν j)
    (hal : ∀ j h a, a ∈ al j h → allowed h a) {j : ℕ} {h : Hist}
    (hl : Lvl kind al ν j h) : Run kind H bound allowed h := by
  induction hl with
  | nil j => exact Run.nil
  | arch _ hk ha ih => exact Run.arch ih hk (hal _ _ _ ha)
  | build I _ hk hc _ hl' ih _ =>
    refine Run.build ih hk hc ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hνH i
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hb i _ (hl' i hi)

/-- Number of builder moves in a position. -/
def numB (h : Hist) : ℕ := (h.filter (fun m => m.isRight)).length

/-- Number of architect moves in a position. -/
def numA (h : Hist) : ℕ := (h.filter (fun m => m.isLeft)).length

@[simp] theorem numB_snoc_inl (h : Hist) (a : ℕ) : numB (h ++ [Sum.inl a]) = numB h := by
  simp [numB, List.filter_append]

@[simp] theorem numB_snoc_inr (h : Hist) (t : Finset ℕ) :
    numB (h ++ [Sum.inr t]) = numB h + 1 := by
  simp only [numB, List.filter_append, List.length_append]
  rfl

@[simp] theorem numA_snoc_inl (h : Hist) (a : ℕ) : numA (h ++ [Sum.inl a]) = numA h + 1 := by
  simp only [numA, List.filter_append, List.length_append]
  rfl

@[simp] theorem numA_snoc_inr (h : Hist) (t : Finset ℕ) :
    numA (h ++ [Sum.inr t]) = numA h := by
  simp [numA, List.filter_append]

theorem numA_add_numB (h : Hist) : numA h + numB h = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h m ih =>
    cases m with
    | inl a =>
      simp only [numA_snoc_inl, numB_snoc_inl, List.length_append, List.length_singleton]
      omega
    | inr t =>
      simp only [numA_snoc_inr, numB_snoc_inr, List.length_append, List.length_singleton]
      omega

variable (reg1 : ∀ h k, kind h = .build k → 1 ≤ k)
  (reg2 : ∀ h a, kind h = .arch → kind (h ++ [Sum.inl a]) ≠ .arch)

include reg1 in
theorem Lvl.numB_le {ν : ℕ → ℕ} {j : ℕ} {h : Hist} (hl : Lvl kind al ν j h) : numB h ≤ j := by
  induction hl with
  | nil j => simp [numB]
  | arch _ hk ha ih => simpa using ih
  | build I _ hk hc hlt hl' ih ih' =>
    have hne : I.Nonempty := by
      by_contra hI
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      have := reg1 _ _ hk
      rw [hI] at hc
      simp at hc
      omega
    obtain ⟨i, hi⟩ := hne
    have h1 := ih' i hi
    have h2 := hlt i hi
    rw [numB_snoc_inr]
    omega

include reg2 in
theorem Lvl.numA_le {ν : ℕ → ℕ} {j : ℕ} {h : Hist} (hl : Lvl kind al ν j h) :
    numA h ≤ numB h + 1 ∧ (kind h = .arch → numA h ≤ numB h) := by
  induction hl with
  | nil j => simp [numA, numB]
  | arch _ hk ha ih =>
    refine ⟨?_, fun hk' => absurd hk' (reg2 _ _ hk)⟩
    have := ih.2 hk
    rw [numA_snoc_inl, numB_snoc_inl]
    omega
  | build I _ hk hc hlt hl' ih ih' =>
    have h1 := ih.1
    rw [numA_snoc_inr, numB_snoc_inr]
    constructor <;> intros <;> omega

include reg1 reg2 in
theorem Lvl.length_le {ν : ℕ → ℕ} {j : ℕ} {h : Hist} (hl : Lvl kind al ν j h) :
    h.length ≤ 2 * j + 1 := by
  have h1 := hl.numB_le reg1
  have h2 := (hl.numA_le reg2).1
  have h3 := numA_add_numB h
  omega

theorem Lvl.unsnoc {ν : ℕ → ℕ} {j : ℕ} {h : Hist} (hl : Lvl kind al ν j h) (hne : h ≠ []) :
    ∃ h' m, h = h' ++ [m] ∧ Lvl kind al ν j h' ∧
      ((∃ a, m = Sum.inl a ∧ a ∈ al j h') ∨
       (∃ I : Finset ℕ, m = Sum.inr (I.image ν) ∧ ∀ i ∈ I, i < j)) := by
  cases hl with
  | nil => exact absurd rfl hne
  | arch hl' hk ha => exact ⟨_, _, rfl, hl', Or.inl ⟨_, rfl, ha⟩⟩
  | build I hl' hk hc hlt hl'' => exact ⟨_, _, rfl, hl', Or.inr ⟨I, rfl, hlt⟩⟩

include reg1 reg2 in
theorem lvl_finite (fin : ∀ j h, (al j h).Finite) (ν : ℕ → ℕ) (j : ℕ) :
    {h | Lvl kind al ν j h}.Finite := by
  classical
  have key : ∀ L : ℕ, {h | Lvl kind al ν j h ∧ h.length ≤ L}.Finite := by
    intro L
    induction L with
    | zero =>
      apply (Set.finite_singleton ([] : Hist)).subset
      rintro h ⟨-, hlen⟩
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    | succ L ih =>
      let step : Hist → Set Hist := fun h' =>
        ((fun a => h' ++ [Sum.inl a]) '' al j h') ∪
        ((fun I : Finset ℕ => h' ++ [Sum.inr (I.image ν)]) '' ((Finset.range j).powerset : Set
          (Finset ℕ)))
      have hstep : ∀ h', (step h').Finite := fun h' =>
        ((fin j h').image _).union ((Finset.finite_toSet _).image _)
      apply (ih.union (ih.biUnion (fun h' _ => hstep h'))).subset
      rintro h ⟨hl, hlen⟩
      by_cases hnil : h = []
      · left
        exact ⟨hl, by simp [hnil]⟩
      · right
        obtain ⟨h', m, rfl, hl', hm⟩ := hl.unsnoc hnil
        simp only [List.length_append, List.length_singleton] at hlen
        refine Set.mem_biUnion (x := h') ⟨hl', by omega⟩ ?_
        rcases hm with ⟨a, rfl, ha⟩ | ⟨I, rfl, hI⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · refine Or.inr ⟨I, ?_, rfl⟩
          simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
          intro i hi
          exact Finset.mem_range.mpr (hI i hi)
  apply (key (2 * j + 1)).subset
  intro h hl
  exact ⟨hl, Lvl.length_le reg1 reg2 hl⟩

include reg1 reg2 in
/-- A sparse enumeration inside `H`: every level-`j` position has bound below `ν j`. -/
theorem exists_sparse (fin : ∀ j h, (al j h).Finite) {H : Set ℕ} (hH : H.Infinite)
    (bound : Hist → ℕ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ (∀ i, ν i ∈ H) ∧
      ∀ j h, Lvl kind al ν j h → bound h < ν j := by
  classical
  have step : ∀ (j : ℕ) (ν' : ℕ → ℕ), ∃ x, x ∈ H ∧ (∀ i < j, ν' i < x) ∧
      ∀ h, Lvl kind al ν' j h → bound h < x := by
    intro j ν'
    have hfin := lvl_finite reg1 reg2 fin ν' j
    have hfin2 : ((bound '' {h | Lvl kind al ν' j h}) ∪ (ν' '' (Finset.range j : Set ℕ))).Finite :=
      (hfin.image bound).union ((Finset.finite_toSet _).image ν')
    obtain ⟨N, hN⟩ := hfin2.bddAbove
    obtain ⟨x, hxH, hx⟩ := hH.exists_gt N
    refine ⟨x, hxH, fun i hi => ?_, fun h hl => ?_⟩
    · exact lt_of_le_of_lt (hN (Or.inr ⟨i, by simpa using hi, rfl⟩)) hx
    · exact lt_of_le_of_lt (hN (Or.inl ⟨h, hl, rfl⟩)) hx
  let pick : ∀ j : ℕ, (∀ i, i < j → ℕ) → ℕ := fun j prev =>
    (step j (fun i => if hi : i < j then prev i hi else 0)).choose
  let ν : ℕ → ℕ := fun j => Nat.strongRecOn j pick
  have hν : ∀ j, ν j = (step j (fun i => if i < j then ν i else 0)).choose := by
    intro j
    have h1 : ν j = pick j (fun i _ => ν i) := Nat.strongRecOn_eq pick j
    exact h1
  have spec := fun j => (step j (fun i => if i < j then ν i else 0)).choose_spec
  refine ⟨ν, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro j
    have := (spec (j + 1)).2.1 j (Nat.lt_succ_self j)
    rw [← hν (j + 1)] at this
    simpa using this
  · intro j
    rw [hν j]
    exact (spec j).1
  · intro j h hl
    rw [hν j]
    apply (spec j).2.2 h
    exact hl.congr (fun i hi => by simp [hi])

end Levels

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The tuple of the first `n` entries of a list, padded with a default value. -/
def tupleOf {A : Type} (d : A) : (n : ℕ) → List A → Tuple A n
  | 0, _ => ()
  | n + 1, l => toLex (l.headD d, tupleOf d n l.tail)

/-- A word of natural numbers from its list of digits. -/
def wordOfList (ds : List ℕ) : Words ℕ := ⟨ds.length, tupleOf 0 ds.length ds⟩

/-- A vertex of the model from its list of words. -/
def ofWords (ws : List (List ℕ)) : Model :=
  ⟨ws.length, tupleOf (⟨0, ()⟩ : Words ℕ) ws.length (ws.map wordOfList)⟩

/-- The state of one tree as seen in one game. The root chunk consists of the indices of
the split words together with the number of words. The header chunk of the current word
consists of its marked digit positions together with its length. -/
structure TS where
  root : Option (Finset ℕ) := none
  words : List (List ℕ) := []
  hdr : Option (Finset ℕ) := none
  cur : List ℕ := []

namespace TS

/-- The number of words of the tree. -/
def n (t : TS) : ℕ := (t.root.getD ∅).sup id

/-- The length of the current word. -/
def m (t : TS) : ℕ := (t.hdr.getD ∅).sup id

/-- The index of the last started word. -/
def wi (t : TS) : ℕ := t.words.length + (if t.hdr = none then 0 else 1)

/-- The tree is finished. -/
def complete (t : TS) : Prop := t.root ≠ none ∧ t.hdr = none ∧ t.words.length = t.n

/-- The next word to be created is a split word. -/
def isG (t : TS) : Prop := t.words.length + 1 ∈ t.root.getD ∅ ∧ t.words.length + 1 < t.n

/-- No further marks will be made by the tree. -/
def exh (t : TS) : Prop :=
  (∀ p ∈ t.root.getD ∅, p ≤ t.wi ∨ p = t.n) ∧ (∀ q ∈ t.hdr.getD ∅, q ≤ t.cur.length ∨ q = t.m)

instance instDecidableComplete (t : TS) : Decidable t.complete := by unfold complete; infer_instance
instance instDecidableIsG (t : TS) : Decidable t.isG := by unfold isG; infer_instance
instance instDecidableExh (t : TS) : Decidable t.exh := by unfold exh; infer_instance

end TS

/-- The state of the two-tree game. `io = true` declares an inside pair. `turn = false`
means that the first tree is active. A pending value records the last architect answer. -/
structure St where
  io : Bool := false
  F : TS := {}
  S : TS := {}
  turn : Bool := false
  pend : Option ℕ := none
  res : Option Bool := none

namespace St

/-- The active tree. -/
def act (s : St) : TS := if s.turn then s.S else s.F

/-- The waiting tree. -/
def oth (s : St) : TS := if s.turn then s.F else s.S

/-- Replace the active tree. -/
def setAct (s : St) (t : TS) : St := if s.turn then { s with S := t } else { s with F := t }

/-- The consistency test applied when a tree has made a mark. `x = false` means that the
first tree has made the mark. -/
def checkAt (io x : Bool) (F S : TS) : Prop :=
  if io then (if x then ¬ F.exh else (F.exh ↔ S.exh))
  else (if x then (S.exh ↔ F.exh) else ¬ S.exh)

instance instDecidableCheckAt (io x : Bool) (F S : TS) : Decidable (checkAt io x F S) := by
  unfold checkAt; infer_instance

/-- The active tree has just made a mark. -/
def afterMark (s : St) : St :=
  if s.oth.complete then { s with res := some false }
  else if s.oth.root = none then { s with turn := !s.turn }
  else if checkAt s.io s.turn s.F s.S then { s with turn := !s.turn }
  else { s with res := some false }

/-- The active tree has just been completed. -/
def afterComplete (adj : Model → Model → Bool) (s : St) : St :=
  if s.oth.complete then { s with res := some (adj (ofWords s.F.words) (ofWords s.S.words)) }
  else { s with turn := !s.turn }

/-- The active tree has just received its root chunk. -/
def afterRoot (s : St) : St :=
  if s.turn then
    (if s.F.complete then (if s.S.exh then s else { s with res := some false })
     else if checkAt s.io false s.F s.S then s else { s with res := some false })
  else s

/-- An architect move. -/
def stepA (s : St) (a : ℕ) : St :=
  if s.act.root = none then
    if s.turn then { s with pend := some a }
    else
      if a % 2 = 1 ∧ a / 2 = 0 then { s with io := true, res := some false }
      else { s with io := decide (a % 2 = 1), pend := some (a / 2) }
  else { s with pend := some (a + 1) }

/-- A builder move. -/
def stepB (adj : Model → Model → Bool) (s : St) (t : Finset ℕ) : St :=
  match s.pend with
  | some _ =>
    if s.act.root = none then
      (({ s with pend := none } : St).setAct { s.act with root := some t }).afterRoot
    else ({ s with pend := none } : St).setAct { s.act with hdr := some t, cur := [] }
  | none =>
    if s.act.hdr = none then s.setAct { s.act with hdr := some t, cur := [] }
    else
      if (s.act.cur ++ [t.sup id]).length = s.act.m then
        if s.act.words.length + 1 = s.act.n then
          (s.setAct { s.act with words := s.act.words ++ [s.act.cur ++ [t.sup id]],
                                 hdr := none, cur := [] }).afterComplete adj
        else s.setAct { s.act with words := s.act.words ++ [s.act.cur ++ [t.sup id]],
                                   hdr := none, cur := [] }
      else if (s.act.cur ++ [t.sup id]).length ∈ s.act.hdr.getD ∅ then
        (s.setAct { s.act with cur := s.act.cur ++ [t.sup id] }).afterMark
      else s.setAct { s.act with cur := s.act.cur ++ [t.sup id] }

/-- The kind of a state. -/
def kind (s : St) : Kind :=
  match s.res with
  | some c => .done c
  | none =>
    match s.pend with
    | some k => .build (k + 1)
    | none =>
      if s.act.root = none then .arch
      else if s.act.hdr ≠ none then .build 1
      else if s.act.isG then .arch else .build 1

end St

section GameDef

variable (adj : Model → Model → Bool)

/-- One move of the game. -/
def stepMv (s : St) (mv : Mv) : St :=
  match mv with
  | Sum.inl a => s.stepA a
  | Sum.inr t => s.stepB adj t

/-- The state reached after a list of moves. -/
def stOf (h : Hist) : St := h.foldl (stepMv adj) {}

/-- The kind of a position. -/
def kindH (h : Hist) : Kind := (stOf adj h).kind

@[simp] theorem stOf_nil : stOf adj [] = {} := rfl

@[simp] theorem stOf_snoc_inl (h : Hist) (a : ℕ) :
    stOf adj (h ++ [Sum.inl a]) = (stOf adj h).stepA a := by
  simp [stOf, stepMv, List.foldl_append]

@[simp] theorem stOf_snoc_inr (h : Hist) (t : Finset ℕ) :
    stOf adj (h ++ [Sum.inr t]) = (stOf adj h).stepB adj t := by
  simp [stOf, stepMv, List.foldl_append]

theorem kindH_reg1 (h : Hist) (k : ℕ) (hk : kindH adj h = .build k) : 1 ≤ k := by
  unfold kindH St.kind at hk
  split at hk
  · cases hk
  · split at hk
    · cases hk; omega
    · split_ifs at hk <;> cases hk <;> omega

theorem kindH_reg2 (h : Hist) (a : ℕ) (hk : kindH adj h = .arch) :
    kindH adj (h ++ [Sum.inl a]) ≠ .arch := by
  have hres : (stOf adj h).res = none := by
    unfold kindH St.kind at hk
    split at hk
    · cases hk
    · assumption
  unfold kindH
  rw [stOf_snoc_inl]
  unfold St.stepA
  split_ifs <;> simp [St.kind, hres]

end GameDef

end OrdinalPartition

end

section

namespace OrdinalPartition

namespace St

/-- A quiescent state in active/other form. -/
def q (io : Bool) (a o : TS) (t : Bool) : St :=
  if t then { io := io, F := o, S := a, turn := true } else { io := io, F := a, S := o, turn :=
    false }

@[simp] theorem q_act (io : Bool) (a o : TS) (t : Bool) : (q io a o t).act = a := by
  cases t <;> rfl

@[simp] theorem q_oth (io : Bool) (a o : TS) (t : Bool) : (q io a o t).oth = o := by
  cases t <;> rfl

@[simp] theorem q_turn (io : Bool) (a o : TS) (t : Bool) : (q io a o t).turn = t := by
  cases t <;> rfl

@[simp] theorem q_pend (io : Bool) (a o : TS) (t : Bool) : (q io a o t).pend = none := by
  cases t <;> rfl

@[simp] theorem q_res (io : Bool) (a o : TS) (t : Bool) : (q io a o t).res = none := by
  cases t <;> rfl

@[simp] theorem q_io (io : Bool) (a o : TS) (t : Bool) : (q io a o t).io = io := by
  cases t <;> rfl

@[simp] theorem q_setAct (io : Bool) (a o : TS) (t : Bool) (a' : TS) :
    (q io a o t).setAct a' = q io a' o t := by
  cases t <;> rfl

/-- The consistency test in active/other form. -/
def checkQ (io t : Bool) (a o : TS) : Prop :=
  checkAt io t (if t then o else a) (if t then a else o)

instance instDecidableCheckQ (io t : Bool) (a o : TS) : Decidable (checkQ io t a o) := by
  unfold checkQ; infer_instance

/-- A finished state. -/
def fin (io : Bool) (a o : TS) (t : Bool) (c : Bool) : St := { q io a o t with res := some c }

@[simp] theorem fin_res (io : Bool) (a o : TS) (t c : Bool) : (fin io a o t c).res = some c := rfl

theorem q_afterMark (io : Bool) (a o : TS) (t : Bool) :
    (q io a o t).afterMark =
      if o.complete then fin io a o t false
      else if o.root = none then q io o a (!t)
      else if checkQ io t a o then q io o a (!t) else fin io a o t false := by
  cases t <;> simp [afterMark, checkQ, q, fin, oth]

theorem q_afterComplete (adj : Model → Model → Bool) (io : Bool) (a o : TS) (t : Bool) :
    (q io a o t).afterComplete adj =
      if o.complete then
        fin io a o t (adj (ofWords (if t then o else a).words) (ofWords (if t then a else o).words))
      else q io o a (!t) := by
  cases t <;> simp [afterComplete, q, fin, oth]

theorem q_afterRoot (io : Bool) (a o : TS) (t : Bool) :
    (q io a o t).afterRoot =
      if t then
        (if o.complete then (if a.exh then q io a o t else fin io a o t false)
         else if checkAt io false o a then q io a o t else fin io a o t false)
      else q io a o t := by
  cases t <;> simp [afterRoot, q, fin]

theorem kind_q_root (io : Bool) (ws : List (List ℕ)) (hd : Option (Finset ℕ)) (cur : List ℕ)
    (o : TS) (t : Bool) : (q io ⟨none, ws, hd, cur⟩ o t).kind = .arch := by
  simp [kind]

theorem kind_q_digit (io : Bool) (r : Finset ℕ) (ws : List (List ℕ)) (Q : Finset ℕ)
    (cur : List ℕ) (o : TS) (t : Bool) :
    (q io ⟨some r, ws, some Q, cur⟩ o t).kind = .build 1 := by
  simp [kind]

theorem kind_q_plain (io : Bool) (r : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) (o : TS)
    (t : Bool) (hg : ¬ (ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id)) :
    (q io ⟨some r, ws, none, cur⟩ o t).kind = .build 1 := by
  have h : ¬ TS.isG ⟨some r, ws, none, cur⟩ := hg
  simp [kind, h]

theorem kind_q_gword (io : Bool) (r : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) (o : TS)
    (t : Bool) (hg : ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id) :
    (q io ⟨some r, ws, none, cur⟩ o t).kind = .arch := by
  have h : TS.isG ⟨some r, ws, none, cur⟩ := hg
  simp [kind, h]

theorem kind_pend (s : St) (k : ℕ) (hr : s.res = none) (hp : s.pend = some k) :
    s.kind = .build (k + 1) := by
  simp [kind, hr, hp]

theorem kind_fin (io : Bool) (a o : TS) (t c : Bool) : (fin io a o t c).kind = .done c := by
  simp [kind, fin]

/-- A plain digit. -/
theorem stepB_digit (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ) (o : TS) (t : Bool) (x : ℕ)
    (h1 : cur.length + 1 ≠ Q.sup id) (h2 : cur.length + 1 ∉ Q) :
    (q io ⟨some r, ws, some Q, cur⟩ o t).stepB adj {x} = q io ⟨some r, ws, some Q, cur ++ [x]⟩ o t
      := by
  simp [stepB, TS.m, h1, h2]

/-- A digit that is a mark. -/
theorem stepB_mark (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ) (o : TS) (t : Bool) (x : ℕ)
    (h1 : cur.length + 1 ≠ Q.sup id) (h2 : cur.length + 1 ∈ Q) :
    (q io ⟨some r, ws, some Q, cur⟩ o t).stepB adj {x} =
      (q io ⟨some r, ws, some Q, cur ++ [x]⟩ o t).afterMark := by
  simp [stepB, TS.m, h1, h2]

/-- A digit that finishes a word which is not the last one. -/
theorem stepB_wordEnd (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ) (o : TS) (t : Bool) (x : ℕ)
    (h1 : cur.length + 1 = Q.sup id) (h2 : ws.length + 1 ≠ r.sup id) :
    (q io ⟨some r, ws, some Q, cur⟩ o t).stepB adj {x} =
      q io ⟨some r, ws ++ [cur ++ [x]], none, []⟩ o t := by
  simp [stepB, TS.m, TS.n, h1, h2]

/-- A digit that finishes the last word. -/
theorem stepB_last (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ) (o : TS) (t : Bool) (x : ℕ)
    (h1 : cur.length + 1 = Q.sup id) (h2 : ws.length + 1 = r.sup id) :
    (q io ⟨some r, ws, some Q, cur⟩ o t).stepB adj {x} =
      (q io ⟨some r, ws ++ [cur ++ [x]], none, []⟩ o t).afterComplete adj := by
  simp [stepB, TS.m, TS.n, h1, h2]

/-- The header of a word without marks. -/
theorem stepB_plainHdr (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (cur : List ℕ) (o : TS) (t : Bool) (T : Finset ℕ) :
    (q io ⟨some r, ws, none, cur⟩ o t).stepB adj T = q io ⟨some r, ws, some T, []⟩ o t := by
  simp [stepB]

/-- The architect answer at a split word. -/
theorem stepA_gword (io : Bool) (r : Finset ℕ) (ws : List (List ℕ)) (hd : Option (Finset ℕ))
    (cur : List ℕ) (o : TS) (t : Bool) (a : ℕ) :
    (q io ⟨some r, ws, hd, cur⟩ o t).stepA a =
      { q io ⟨some r, ws, hd, cur⟩ o t with pend := some (a + 1) } := by
  simp [stepA]

/-- The header of a split word. -/
theorem stepB_gHdr (adj : Model → Model → Bool) (io : Bool) (r : Finset ℕ)
    (ws : List (List ℕ)) (hd : Option (Finset ℕ)) (cur : List ℕ) (o : TS) (t : Bool) (k : ℕ)
    (T : Finset ℕ) :
    ({ q io ⟨some r, ws, hd, cur⟩ o t with pend := some k } : St).stepB adj T =
      q io ⟨some r, ws, some T, []⟩ o t := by
  cases t <;> simp [stepB, q, act, setAct]

/-- The architect answer at the root of the second tree. -/
theorem stepA_rootS (io : Bool) (ws : List (List ℕ)) (hd : Option (Finset ℕ)) (cur : List ℕ)
    (o : TS) (a : ℕ) :
    (q io ⟨none, ws, hd, cur⟩ o true).stepA a =
      { q io ⟨none, ws, hd, cur⟩ o true with pend := some a } := by
  simp [stepA]

/-- The root chunk. -/
theorem stepB_root (adj : Model → Model → Bool) (io : Bool) (ws : List (List ℕ))
    (hd : Option (Finset ℕ)) (cur : List ℕ) (o : TS) (t : Bool) (k : ℕ) (T : Finset ℕ) :
    ({ q io ⟨none, ws, hd, cur⟩ o t with pend := some k } : St).stepB adj T =
      (q io ⟨some T, ws, hd, cur⟩ o t).afterRoot := by
  cases t <;> simp [stepB, q, act, setAct]

end St

/-- Standing assumptions on the label enumeration and the architect's allowed answers. -/
structure Setup (adj : Model → Model → Bool) (al : ℕ → Hist → Set ℕ) (ν : ℕ → ℕ) : Prop where
  almono : ∀ j j' h, j ≤ j' → al j h ⊆ al j' h
  mono : StrictMono ν
  pos : ∀ i, 0 < ν i

/-- Level-`j` positions of the tree game. -/
abbrev Lev (adj : Model → Model → Bool) (al : ℕ → Hist → Set ℕ) (ν : ℕ → ℕ) (j : ℕ) (h : Hist) :
    Prop := Lvl (kindH adj) al ν j h

/-- `k` consecutive labels starting at index `j`. -/
def dg (ν : ℕ → ℕ) (j k : ℕ) : List ℕ := (List.range k).map (fun i => ν (j + i))

/-- `k` single-label builder moves starting at index `j`. -/
def digs (ν : ℕ → ℕ) (j k : ℕ) : Hist := (List.range k).map (fun i => Sum.inr {ν (j + i)})

@[simp] theorem dg_zero (ν : ℕ → ℕ) (j : ℕ) : dg ν j 0 = [] := rfl

@[simp] theorem digs_zero (ν : ℕ → ℕ) (j : ℕ) : digs ν j 0 = [] := rfl

theorem dg_succ (ν : ℕ → ℕ) (j k : ℕ) : dg ν j (k + 1) = dg ν j k ++ [ν (j + k)] := by
  simp [dg, List.range_succ]

theorem digs_succ (ν : ℕ → ℕ) (j k : ℕ) :
    digs ν j (k + 1) = digs ν j k ++ [Sum.inr {ν (j + k)}] := by
  simp [digs, List.range_succ]

@[simp] theorem dg_length (ν : ℕ → ℕ) (j k : ℕ) : (dg ν j k).length = k := by simp [dg]

theorem dg_add (ν : ℕ → ℕ) (j k l : ℕ) : dg ν j (k + l) = dg ν j k ++ dg ν (j + k) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, dg_succ, ih, dg_succ, List.append_assoc, Nat.add_assoc]

section HistMoves

variable {adj : Model → Model → Bool} {al : ℕ → Hist → Set ℕ} {ν : ℕ → ℕ}

theorem Lev.mono' (su : Setup adj al ν) {j j' : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    (hj : j ≤ j') : Lev adj al ν j' h := Lvl.mono su.almono hl hj

theorem Lev.archStep {j : ℕ} {h : Hist} {a : ℕ} (hl : Lev adj al ν j h)
    (hk : (stOf adj h).kind = .arch) (ha : a ∈ al j h) : Lev adj al ν j (h ++ [Sum.inl a]) :=
  Lvl.arch hl hk ha

theorem Lev.buildStep (su : Setup adj al ν) {j j' : ℕ} {h : Hist} {k : ℕ}
    (hl : Lev adj al ν j h) (hk : (stOf adj h).kind = .build k) (I : Finset ℕ)
    (hc : I.card = k) (hI : ∀ i ∈ I, j ≤ i ∧ i < j') (hj : j ≤ j') :
    Lev adj al ν j' (h ++ [Sum.inr (I.image ν)]) :=
  Lvl.build I (hl.mono' su hj) hk
    ((Finset.card_image_of_injective I su.mono.injective).trans hc)
    (fun i hi => (hI i hi).2) (fun i hi => hl.mono' su (hI i hi).1)

theorem Lev.buildOne (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    (hk : (stOf adj h).kind = .build 1) : Lev adj al ν (j + 1) (h ++ [Sum.inr {ν j}]) := by
  have := hl.buildStep su hk {j} (by simp) (j' := j + 1) (by simp) (by omega)
  simpa using this

/-- Digits inside a word that reach neither a mark nor the end of the word. -/
theorem run_digits (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, some Q, cur⟩ o t) (k : ℕ)
    (hk : cur.length + k < Q.sup id) (hQ : ∀ x ∈ Q, x ≤ cur.length ∨ cur.length + k < x) :
    Lev adj al ν (j + k) (h ++ digs ν j k) ∧
      stOf adj (h ++ digs ν j k) = St.q io ⟨some r, ws, some Q, cur ++ dg ν j k⟩ o t := by
  induction k with
  | zero => simpa using ⟨hl, hs⟩
  | succ k ih =>
    obtain ⟨hl', hs'⟩ := ih (by omega) (fun x hx => by have := hQ x hx; omega)
    rw [digs_succ, dg_succ, ← List.append_assoc, ← List.append_assoc]
    refine ⟨?_, ?_⟩
    · have := hl'.buildOne su (by rw [hs']; exact St.kind_q_digit ..)
      simpa [Nat.add_assoc] using this
    · rw [stOf_snoc_inr, hs', St.stepB_digit]
      · simp only [List.length_append, dg_length]; omega
      · simp only [List.length_append, dg_length]
        intro hx
        have := hQ _ hx
        omega

/-- Digits inside a word up to and including the next mark. -/
theorem run_to_mark (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, some Q, cur⟩ o t) (x : ℕ)
    (hx : x ∈ Q) (hcx : cur.length < x) (hxm : x < Q.sup id)
    (hQ : ∀ y ∈ Q, y ≤ cur.length ∨ x ≤ y) :
    Lev adj al ν (j + (x - cur.length)) (h ++ digs ν j (x - cur.length)) ∧
      stOf adj (h ++ digs ν j (x - cur.length)) =
        (St.q io ⟨some r, ws, some Q, cur ++ dg ν j (x - cur.length)⟩ o t).afterMark := by
  obtain ⟨k, hk⟩ : ∃ k, x - cur.length = k + 1 := ⟨x - cur.length - 1, by omega⟩
  obtain ⟨hl', hs'⟩ := run_digits su hl hs k (by omega)
    (fun y hy => by have := hQ y hy; omega)
  rw [hk, digs_succ, dg_succ, ← List.append_assoc, ← List.append_assoc]
  refine ⟨?_, ?_⟩
  · have := hl'.buildOne su (by rw [hs']; exact St.kind_q_digit ..)
    simpa [Nat.add_assoc] using this
  · rw [stOf_snoc_inr, hs', St.stepB_mark]
    · simp only [List.length_append, dg_length]; omega
    · simp only [List.length_append, dg_length]
      have : cur.length + k + 1 = x := by omega
      rw [this]
      exact hx

/-- Digits inside a word up to its end, when the word is not the last one. -/
theorem run_to_end (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, some Q, cur⟩ o t)
    (hcm : cur.length < Q.sup id) (hQ : ∀ y ∈ Q, y ≤ cur.length ∨ y = Q.sup id)
    (hw : ws.length + 1 ≠ r.sup id) :
    Lev adj al ν (j + (Q.sup id - cur.length)) (h ++ digs ν j (Q.sup id - cur.length)) ∧
      stOf adj (h ++ digs ν j (Q.sup id - cur.length)) =
        St.q io ⟨some r, ws ++ [cur ++ dg ν j (Q.sup id - cur.length)], none, []⟩ o t := by
  obtain ⟨k, hk⟩ : ∃ k, Q.sup id - cur.length = k + 1 := ⟨Q.sup id - cur.length - 1, by omega⟩
  obtain ⟨hl', hs'⟩ := run_digits su hl hs k (by omega)
    (fun y hy => by have := hQ y hy; omega)
  rw [hk, digs_succ, dg_succ, ← List.append_assoc, ← List.append_assoc]
  refine ⟨?_, ?_⟩
  · have := hl'.buildOne su (by rw [hs']; exact St.kind_q_digit ..)
    simpa [Nat.add_assoc] using this
  · rw [stOf_snoc_inr, hs', St.stepB_wordEnd _ _ _ _ _ _ _ _ _ _ hw]
    simp only [List.length_append, dg_length]; omega

/-- Digits inside the last word up to its end. -/
theorem run_to_last (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, some Q, cur⟩ o t)
    (hcm : cur.length < Q.sup id) (hQ : ∀ y ∈ Q, y ≤ cur.length ∨ y = Q.sup id)
    (hw : ws.length + 1 = r.sup id) :
    Lev adj al ν (j + (Q.sup id - cur.length)) (h ++ digs ν j (Q.sup id - cur.length)) ∧
      stOf adj (h ++ digs ν j (Q.sup id - cur.length)) =
        (St.q io ⟨some r, ws ++ [cur ++ dg ν j (Q.sup id - cur.length)], none, []⟩ o
          t).afterComplete adj := by
  obtain ⟨k, hk⟩ : ∃ k, Q.sup id - cur.length = k + 1 := ⟨Q.sup id - cur.length - 1, by omega⟩
  obtain ⟨hl', hs'⟩ := run_digits su hl hs k (by omega)
    (fun y hy => by have := hQ y hy; omega)
  rw [hk, digs_succ, dg_succ, ← List.append_assoc, ← List.append_assoc]
  refine ⟨?_, ?_⟩
  · have := hl'.buildOne su (by rw [hs']; exact St.kind_q_digit ..)
    simpa [Nat.add_assoc] using this
  · rw [stOf_snoc_inr, hs', St.stepB_last _ _ _ _ _ _ _ _ _ _ hw]
    simp only [List.length_append, dg_length]; omega

/-- The header of a word without marks. -/
theorem step_plainHdr (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {cur : List ℕ} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, cur⟩ o t)
    (hg : ¬ (ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id)) :
    Lev adj al ν (j + 1) (h ++ [Sum.inr {ν j}]) ∧
      stOf adj (h ++ [Sum.inr {ν j}]) = St.q io ⟨some r, ws, some {ν j}, []⟩ o t := by
  refine ⟨hl.buildOne su (by rw [hs]; exact St.kind_q_plain _ _ _ _ _ _ hg), ?_⟩
  rw [stOf_snoc_inr, hs, St.stepB_plainHdr]

/-- The architect answer and header of a split word. -/
theorem step_gHdr (su : Setup adj al ν) {j j' : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {cur : List ℕ} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, cur⟩ o t)
    (hg : ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id) {a : ℕ} (ha : a ∈ al j h)
    (I : Finset ℕ) (hc : I.card = a + 2) (hI : ∀ i ∈ I, j ≤ i ∧ i < j') (hj : j ≤ j') :
    Lev adj al ν j' (h ++ [Sum.inl a] ++ [Sum.inr (I.image ν)]) ∧
      stOf adj (h ++ [Sum.inl a] ++ [Sum.inr (I.image ν)]) =
        St.q io ⟨some r, ws, some (I.image ν), []⟩ o t := by
  have hl1 : Lev adj al ν j (h ++ [Sum.inl a]) :=
    hl.archStep (by rw [hs]; exact St.kind_q_gword _ _ _ _ _ _ hg) ha
  have hs1 : stOf adj (h ++ [Sum.inl a]) =
      { St.q io ⟨some r, ws, none, cur⟩ o t with pend := some (a + 1) } := by
    rw [stOf_snoc_inl, hs, St.stepA_gword]
  refine ⟨hl1.buildStep su (by rw [hs1]; exact St.kind_pend _ _ (by simp) rfl) I hc hI hj, ?_⟩
  rw [stOf_snoc_inr, hs1, St.stepB_gHdr]

/-- The header of a word without marks, using any fresh label. -/
theorem step_plainHdr' (su : Setup adj al ν) {j i : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    (hji : j ≤ i) {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, none, cur⟩ o t)
    (hg : ¬ (ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id)) :
    Lev adj al ν (i + 1) (h ++ [Sum.inr {ν i}]) ∧
      stOf adj (h ++ [Sum.inr {ν i}]) = St.q io ⟨some r, ws, some {ν i}, []⟩ o t :=
  step_plainHdr su (hl.mono' su hji) hs hg

/-- A whole word without marks that is not the last word. -/
theorem step_plainWord (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, []⟩ o t)
    (hg : ¬ (ws.length + 1 ∈ r ∧ ws.length + 1 < r.sup id))
    (hw : ws.length + 1 ≠ r.sup id) :
    Lev adj al ν (j + 1 + ν j) (h ++ (Sum.inr {ν j} :: digs ν (j + 1) (ν j))) ∧
      stOf adj (h ++ (Sum.inr {ν j} :: digs ν (j + 1) (ν j))) =
        St.q io ⟨some r, ws ++ [dg ν (j + 1) (ν j)], none, []⟩ o t := by
  obtain ⟨hl1, hs1⟩ := step_plainHdr su hl hs hg
  have h2 := run_to_end su hl1 hs1 (by simpa using su.pos j) (by simp) hw
  simpa using h2

/-- A whole word without marks that is the last word. -/
theorem step_lastWord (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, []⟩ o t)
    (hw : ws.length + 1 = r.sup id) :
    Lev adj al ν (j + 1 + ν j) (h ++ (Sum.inr {ν j} :: digs ν (j + 1) (ν j))) ∧
      stOf adj (h ++ (Sum.inr {ν j} :: digs ν (j + 1) (ν j))) =
        (St.q io ⟨some r, ws ++ [dg ν (j + 1) (ν j)], none, []⟩ o t).afterComplete adj := by
  obtain ⟨hl1, hs1⟩ := step_plainHdr su hl hs (by omega)
  have h2 := run_to_last su hl1 hs1 (by simpa using su.pos j) (by simp) hw
  simpa using h2

/-- The digits of `k` consecutive words without marks, starting at label index `j`. -/
def fillWords (ν : ℕ → ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => []
  | j, k + 1 => dg ν (j + 1) (ν j) :: fillWords ν (j + 1 + ν j) k

/-- The label index reached after `k` consecutive words without marks. -/
def fillEnd (ν : ℕ → ℕ) : ℕ → ℕ → ℕ
  | j, 0 => j
  | j, k + 1 => fillEnd ν (j + 1 + ν j) k

/-- The moves building `k` consecutive words without marks. -/
def fillMoves (ν : ℕ → ℕ) : ℕ → ℕ → Hist
  | _, 0 => []
  | j, k + 1 => (Sum.inr {ν j} :: digs ν (j + 1) (ν j)) ++ fillMoves ν (j + 1 + ν j) k

@[simp] theorem fillWords_length (ν : ℕ → ℕ) (j k : ℕ) : (fillWords ν j k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [fillWords, ih]

theorem le_fillEnd (ν : ℕ → ℕ) (j k : ℕ) : j ≤ fillEnd ν j k := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (by omega) (ih (j + 1 + ν j))

/-- Consecutive words without marks, none of which is the last word. -/
theorem fill_run (su : Setup adj al ν) (k : ℕ) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, []⟩ o t)
    (hno : ∀ i, ws.length < i → i ≤ ws.length + k → i ∉ r)
    (hlt : ws.length + k < r.sup id) :
    Lev adj al ν (fillEnd ν j k) (h ++ fillMoves ν j k) ∧
      stOf adj (h ++ fillMoves ν j k) = St.q io ⟨some r, ws ++ fillWords ν j k, none, []⟩ o t := by
  induction k generalizing j h ws with
  | zero => simpa [fillEnd, fillMoves, fillWords] using ⟨hl, hs⟩
  | succ k ih =>
    obtain ⟨hl1, hs1⟩ := step_plainWord su hl hs
      (fun hg => hno _ (Nat.lt_succ_self _) (by omega) hg.1) (by omega)
    have hlen : (ws ++ [dg ν (j + 1) (ν j)]).length = ws.length + 1 := by simp
    have := ih hl1 hs1 (fun i hi1 hi2 => hno i (by omega) (by omega))
      (by omega)
    simpa [fillEnd, fillMoves, fillWords, List.append_assoc] using this

/-- The first architect answer and the root chunk of the first tree. -/
theorem step_rootF (su : Setup adj al ν) {j j' : ℕ} (io : Bool) (d : ℕ)
    (hd : ¬ (io = true ∧ d = 0)) (ha : (if io then 1 else 0) + 2 * d ∈ al j [])
    (I : Finset ℕ) (hc : I.card = d + 1) (hI : ∀ i ∈ I, j ≤ i ∧ i < j') (hj : j ≤ j') :
    Lev adj al ν j' ([Sum.inl ((if io then 1 else 0) + 2 * d)] ++ [Sum.inr (I.image ν)]) ∧
      stOf adj ([Sum.inl ((if io then 1 else 0) + 2 * d)] ++ [Sum.inr (I.image ν)]) =
        St.q io ⟨some (I.image ν), [], none, []⟩ {} false := by
  have hl0 : Lev adj al ν j [] := Lvl.nil j
  have hk0 : (stOf adj []).kind = .arch := by simp [St.kind, St.act]
  have hl1 : Lev adj al ν j ([] ++ [Sum.inl ((if io then 1 else 0) + 2 * d)]) :=
    hl0.archStep hk0 ha
  have hs1 : stOf adj ([Sum.inl ((if io then 1 else 0) + 2 * d)]) =
      { io := io, pend := some d } := by
    change stOf adj ([] ++ [Sum.inl ((if io then 1 else 0) + 2 * d)]) = _
    rw [stOf_snoc_inl, stOf_nil]
    cases io
    · simp [St.stepA, St.act]
    · have : d ≠ 0 := fun h0 => hd ⟨rfl, h0⟩
      simp [St.stepA, St.act, this]
      omega
  refine ⟨hl1.buildStep su (by
    change (stOf adj [Sum.inl ((if io then 1 else 0) + 2 * d)]).kind = _
    rw [hs1]; exact St.kind_pend _ _ rfl rfl) I hc hI hj, ?_⟩
  rw [stOf_snoc_inr, hs1]
  simp [St.stepB, St.act, St.setAct, St.afterRoot, St.q]

/-- The architect answer and the root chunk of the second tree. -/
theorem step_rootS (su : Setup adj al ν) {j j' : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {o : TS} (hs : stOf adj h = St.q io ⟨none, [], none, []⟩ o true) {a : ℕ}
    (ha : a ∈ al j h) (I : Finset ℕ) (hc : I.card = a + 1) (hI : ∀ i ∈ I, j ≤ i ∧ i < j')
    (hj : j ≤ j') :
    Lev adj al ν j' (h ++ [Sum.inl a] ++ [Sum.inr (I.image ν)]) ∧
      stOf adj (h ++ [Sum.inl a] ++ [Sum.inr (I.image ν)]) =
        (St.q io ⟨some (I.image ν), [], none, []⟩ o true).afterRoot := by
  have hl1 : Lev adj al ν j (h ++ [Sum.inl a]) :=
    hl.archStep (by rw [hs]; exact St.kind_q_root ..) ha
  have hs1 : stOf adj (h ++ [Sum.inl a]) =
      { St.q io ⟨none, [], none, []⟩ o true with pend := some a } := by
    rw [stOf_snoc_inl, hs, St.stepA_rootS]
  refine ⟨hl1.buildStep su (by rw [hs1]; exact St.kind_pend _ _ (by simp) rfl) I hc hI hj, ?_⟩
  rw [stOf_snoc_inr, hs1, St.stepB_root]

end HistMoves

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The address of a path of parameters. -/
def cd (l : List ℕ) : ℕ := l.foldl (fun acc x => Nat.pair acc x + 1) 0

@[simp] theorem cd_nil : cd [] = 0 := rfl

@[simp] theorem cd_snoc (l : List ℕ) (x : ℕ) : cd (l ++ [x]) = Nat.pair (cd l) x + 1 := by
  simp [cd, List.foldl_append]

theorem cd_injective : Function.Injective cd := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro l' h
    induction l' using List.reverseRecOn with
    | nil => rfl
    | append_singleton l' x _ => simp at h
  | append_singleton l x ih =>
    intro l' h
    induction l' using List.reverseRecOn with
    | nil => simp at h
    | append_singleton l' x' _ =>
      simp only [cd_snoc, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [ih h.1, h.2]

theorem cd_lt_snoc (l : List ℕ) (x : ℕ) : cd l < cd (l ++ [x]) := by
  rw [cd_snoc]
  exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)

theorem cd_snoc_lt_snoc (l : List ℕ) {x y : ℕ} (h : x < y) : cd (l ++ [x]) < cd (l ++ [y]) := by
  rw [cd_snoc, cd_snoc]
  exact Nat.succ_lt_succ (Nat.pair_lt_pair_right _ h)

/-- The least element of `S` above `c`, or the maximum of `S` if there is none. -/
def nxt (S : Finset ℕ) (c : ℕ) : ℕ :=
  if h : (S.filter (c < ·)).Nonempty then (S.filter (c < ·)).min' h else S.sup id

theorem nxt_spec {S : Finset ℕ} {c : ℕ} (h : c < S.sup id) :
    nxt S c ∈ S ∧ c < nxt S c ∧ ∀ y ∈ S, y ≤ c ∨ nxt S c ≤ y := by
  obtain ⟨y, hy, hcy⟩ := (Finset.lt_sup_iff (f := id)).mp h
  have hne : (S.filter (c < ·)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hcy⟩⟩
  have hm := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hm
  refine ⟨by simpa [nxt, hne] using hm.1, by simp [nxt, hne], fun z hz => ?_⟩
  by_cases hz' : z ≤ c
  · exact Or.inl hz'
  · right
    simp only [nxt, hne, dite_eq_left]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, by omega⟩)

theorem nxt_le_sup (S : Finset ℕ) (c : ℕ) : nxt S c ≤ S.sup id := by
  unfold nxt
  split_ifs with h
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact le_rfl

theorem sup_image_Ico {ν : ℕ → ℕ} (hν : StrictMono ν) (b k : ℕ) :
    ((Finset.Ico b (b + k + 1)).image ν).sup id = ν (b + k) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hν.monotone (by have := Finset.mem_Ico.mp hi; omega)
  · exact Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨b + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)

/-- One canonical cell. From the state `c`, with parameter `x` and first label index `b`,
it returns the new state and the last label index used. -/
def cell (ν : ℕ → ℕ) (c : TS) (x b : ℕ) : TS × ℕ :=
  match c.root, c.hdr with
  | none, _ =>
    (⟨some ((Finset.Ico b (b + x + 2)).image ν), fillWords ν (b + x + 2) (ν b - 1),
        some ((Finset.Ico (fillEnd ν (b + x + 2) (ν b - 1))
          (fillEnd ν (b + x + 2) (ν b - 1) + 2)).image ν),
        dg ν (fillEnd ν (b + x + 2) (ν b - 1) + 2) (ν (fillEnd ν (b + x + 2) (ν b - 1)))⟩,
      fillEnd ν (b + x + 2) (ν b - 1) + 2 + ν (fillEnd ν (b + x + 2) (ν b - 1)))
  | some _, none => (c, b)
  | some P, some Q =>
    if nxt Q c.cur.length < Q.sup id then
      (⟨some P, c.words, some Q, c.cur ++ dg ν b (nxt Q c.cur.length - c.cur.length)⟩,
        b + (nxt Q c.cur.length - c.cur.length))
    else
      if nxt P (c.words.length + 1) < P.sup id then
        (⟨some P,
          c.words ++ [c.cur ++ dg ν b (Q.sup id - c.cur.length)] ++
            fillWords ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1),
          some ((Finset.Ico
            (fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1))
            (fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1) + x + 2)).image ν),
          dg ν (fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1) + x + 2)
            (ν (fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1)))⟩,
          fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1) + x + 2 +
            ν (fillEnd ν (b + (Q.sup id - c.cur.length))
              (nxt P (c.words.length + 1) - (c.words.length + 1) - 1)))
      else
        (⟨some P,
          c.words ++ [c.cur ++ dg ν b (Q.sup id - c.cur.length)] ++
            fillWords ν (b + (Q.sup id - c.cur.length)) (P.sup id - (c.words.length + 1) - 1) ++
            [dg ν (fillEnd ν (b + (Q.sup id - c.cur.length))
              (P.sup id - (c.words.length + 1) - 1) + 1)
              (ν (fillEnd ν (b + (Q.sup id - c.cur.length))
                (P.sup id - (c.words.length + 1) - 1)))],
          none, []⟩,
          fillEnd ν (b + (Q.sup id - c.cur.length)) (P.sup id - (c.words.length + 1) - 1) + 1 +
            ν (fillEnd ν (b + (Q.sup id - c.cur.length)) (P.sup id - (c.words.length + 1) - 1)))

theorem le_cell_end (ν : ℕ → ℕ) (c : TS) (x b : ℕ) : b ≤ (cell ν c x b).2 := by
  unfold cell
  split
  · have h := le_fillEnd ν (b + x + 2) (ν b - 1)
    simp only
    omega
  · exact le_rfl
  · rename_i P Q hP hQ
    split_ifs
    · simp
    · have h := le_fillEnd ν (b + (Q.sup id - c.cur.length))
        (nxt P (c.words.length + 1) - (c.words.length + 1) - 1)
      simp only
      omega
    · have h := le_fillEnd ν (b + (Q.sup id - c.cur.length))
        (P.sup id - (c.words.length + 1) - 1)
      simp only
      omega

/-- The global recursion over addresses: the last label index used at an address and the
state reached at the end of the path with that address. -/
def canon (ν : ℕ → ℕ) : ℕ → ℕ × TS
  | 0 => (0, {})
  | a + 1 =>
    ((cell ν (canon ν (Nat.unpair a).1).2 (Nat.unpair a).2 ((canon ν a).1 + 1)).2,
     (cell ν (canon ν (Nat.unpair a).1).2 (Nat.unpair a).2 ((canon ν a).1 + 1)).1)
termination_by a => a
decreasing_by
  all_goals first | exact Nat.lt_succ_of_le (Nat.unpair_left_le _) | exact Nat.lt_succ_self _

/-- The last label index used at an address. -/
def en (ν : ℕ → ℕ) (a : ℕ) : ℕ := (canon ν a).1

/-- The canonical state at the end of a path. -/
def cst (ν : ℕ → ℕ) (l : List ℕ) : TS := (canon ν (cd l)).2

/-- The first label index of the cell that extends the path `l` by `x`. -/
def bs (ν : ℕ → ℕ) (l : List ℕ) (x : ℕ) : ℕ := en ν (Nat.pair (cd l) x) + 1

@[simp] theorem cst_nil (ν : ℕ → ℕ) : cst ν [] = {} := by
  simp [cst, canon]

theorem cst_snoc (ν : ℕ → ℕ) (l : List ℕ) (x : ℕ) :
    cst ν (l ++ [x]) = (cell ν (cst ν l) x (bs ν l x)).1 := by
  simp only [cst, cd_snoc, bs, en]
  rw [canon]
  simp [Nat.unpair_pair]

theorem en_snoc (ν : ℕ → ℕ) (l : List ℕ) (x : ℕ) :
    en ν (cd (l ++ [x])) = (cell ν (cst ν l) x (bs ν l x)).2 := by
  simp only [cst, cd_snoc, bs, en]
  rw [canon]
  simp [Nat.unpair_pair]

theorem en_lt_succ (ν : ℕ → ℕ) (a : ℕ) : en ν a < en ν (a + 1) := by
  simp only [en]
  rw [canon]
  exact Nat.lt_of_succ_le (le_cell_end ν _ _ _)

theorem en_strictMono (ν : ℕ → ℕ) : StrictMono (en ν) :=
  strictMono_nat_of_lt_succ (en_lt_succ ν)

theorem le_en (ν : ℕ → ℕ) (a : ℕ) : a ≤ en ν a := (en_strictMono ν).le_apply

theorem lt_bs (ν : ℕ → ℕ) (l : List ℕ) (x : ℕ) : x < bs ν l x := by
  have h1 := le_en ν (Nat.pair (cd l) x)
  have h2 := Nat.right_le_pair (cd l) x
  simp only [bs]
  omega

/-- Cells at smaller addresses use smaller label indices. -/
theorem en_lt_bs (ν : ℕ → ℕ) {l l' : List ℕ} {x x' : ℕ} (h : cd (l ++ [x]) < cd (l' ++ [x'])) :
    en ν (cd (l ++ [x])) < bs ν l' x' := by
  rw [cd_snoc, cd_snoc] at h
  have := (en_strictMono ν).monotone (show cd (l ++ [x]) ≤ Nat.pair (cd l') x' by
    rw [cd_snoc]; omega)
  simp only [bs]
  omega

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- Keep the elements of a chunk that satisfy `keep`, together with its maximum. -/
def restr (S : Finset ℕ) (keep : ℕ → Prop) [DecidablePred keep] : Finset ℕ :=
  S.filter keep ∪ {S.sup id}

theorem mem_restr {S : Finset ℕ} {keep : ℕ → Prop} [DecidablePred keep] {y : ℕ} :
    y ∈ restr S keep ↔ (y ∈ S ∧ keep y) ∨ y = S.sup id := by
  simp [restr, or_comm]

theorem sup_restr (S : Finset ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    (restr S keep).sup id = S.sup id := by
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    rcases mem_restr.mp hy with ⟨hyS, -⟩ | rfl
    · exact Finset.le_sup (f := id) hyS
    · exact le_rfl
  · exact Finset.le_sup (f := id) (mem_restr.mpr (Or.inr rfl))

theorem restr_image_Ico {ν : ℕ → ℕ} (hν : StrictMono ν) (b k : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] :
    restr ((Finset.Ico b (b + k + 1)).image ν) keep =
      (((Finset.Ico b (b + k)).filter (fun i => keep (ν i))) ∪ {b + k}).image ν := by
  ext y
  rw [mem_restr, sup_image_Ico hν]
  simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_union, Finset.mem_filter,
    Finset.mem_singleton]
  constructor
  · rintro (⟨⟨i, hi, rfl⟩, hk⟩ | rfl)
    · by_cases hik : i = b + k
      · exact ⟨i, Or.inr hik, rfl⟩
      · exact ⟨i, Or.inl ⟨⟨hi.1, by omega⟩, hk⟩, rfl⟩
    · exact ⟨b + k, Or.inr rfl, rfl⟩
  · rintro ⟨i, (⟨hi, hk⟩ | rfl), rfl⟩
    · exact Or.inl ⟨⟨i, ⟨hi.1, by omega⟩, rfl⟩, hk⟩
    · exact Or.inr rfl

section Plays

variable {adj : Model → Model → Bool} {al : ℕ → Hist → Set ℕ} {ν : ℕ → ℕ}

/-- Digits up to a canonical mark, which may or may not be a mark of the game. -/
theorem play_digits (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io ⟨some r, ws, some Q, cur⟩ o t) (x : ℕ)
    (hcx : cur.length < x) (hxm : x < Q.sup id) (hQ : ∀ y ∈ Q, y ≤ cur.length ∨ x ≤ y) :
    Lev adj al ν (j + (x - cur.length)) (h ++ digs ν j (x - cur.length)) ∧
      stOf adj (h ++ digs ν j (x - cur.length)) =
        if x ∈ Q then
          (St.q io ⟨some r, ws, some Q, cur ++ dg ν j (x - cur.length)⟩ o t).afterMark
        else St.q io ⟨some r, ws, some Q, cur ++ dg ν j (x - cur.length)⟩ o t := by
  by_cases hx : x ∈ Q
  · rw [ite_eq_left hx]
    exact run_to_mark su hl hs x hx hcx hxm hQ
  · rw [ite_eq_right hx]
    apply run_digits su hl hs (x - cur.length) (by omega)
    intro y hy
    rcases hQ y hy with h1 | h1
    · exact Or.inl h1
    · right
      have : y ≠ x := fun e => hx (e ▸ hy)
      omega

/-- The creation of a word whose canonical header is `ν '' [b, b + x + 2)`, followed by the
digits up to its first canonical mark. -/
theorem play_newWord (su : Setup adj al ν) {j : ℕ} {h : Hist} (hl : Lev adj al ν j h)
    {io : Bool} {r : Finset ℕ} {ws : List (List ℕ)} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some r, ws, none, []⟩ o t) (hlt : ws.length + 1 < r.sup id)
    (b x : ℕ) (hjb : j ≤ b) (keep : ℕ → Prop) [DecidablePred keep]
    (hG : ws.length + 1 ∈ r ↔ ∃ i, b ≤ i ∧ i ≤ b + x ∧ keep (ν i))
    (hal : ∀ (h' : Hist) (a : ℕ), a ≤ x → a ∈ al b h') :
    ∃ h', Lev adj al ν (b + x + 2 + ν b) h' ∧
      stOf adj h' =
        if keep (ν b) then
          (St.q io ⟨some r, ws, some (restr ((Finset.Ico b (b + x + 2)).image ν) keep),
            dg ν (b + x + 2) (ν b)⟩ o t).afterMark
        else St.q io ⟨some r, ws, some (restr ((Finset.Ico b (b + x + 2)).image ν) keep),
            dg ν (b + x + 2) (ν b)⟩ o t := by
  classical
  set I' : Finset ℕ := ((Finset.Ico b (b + x + 1)).filter (fun i => keep (ν i))) ∪ {b + x + 1}
    with hI'
  have hQ' : restr ((Finset.Ico b (b + x + 2)).image ν) keep = I'.image ν :=
    restr_image_Ico su.mono b (x + 1) keep
  have hsupQ : (restr ((Finset.Ico b (b + x + 2)).image ν) keep).sup id = ν (b + x + 1) := by
    rw [sup_restr]
    exact sup_image_Ico su.mono b (x + 1)
  have hI'mem : ∀ i ∈ I', b ≤ i ∧ i < b + x + 2 := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      omega
    · have := Finset.mem_singleton.mp hi
      omega
  -- the header
  have hdr : ∃ h1, Lev adj al ν (b + x + 2) h1 ∧
      stOf adj h1 = St.q io ⟨some r, ws, some (I'.image ν), []⟩ o t := by
    by_cases hg : ws.length + 1 ∈ r
    · have hcard : 2 ≤ I'.card := by
        obtain ⟨i, hi1, hi2, hi3⟩ := hG.mp hg
        have h1 : i ∈ I' := Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, hi3⟩))
        have h2 : b + x + 1 ∈ I' := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        have hne : i ≠ b + x + 1 := by omega
        calc 2 = ({i, b + x + 1} : Finset ℕ).card := by
              rw [Finset.card_pair hne]
          _ ≤ I'.card := Finset.card_le_card (by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact h1
              · rw [Finset.mem_singleton.mp hy]; exact h2)
      have hle : I'.card ≤ x + 2 := by
        calc I'.card ≤ (Finset.Ico b (b + x + 2)).card :=
              Finset.card_le_card (fun i hi => Finset.mem_Ico.mpr (hI'mem i hi))
          _ = x + 2 := by simp; omega
      obtain ⟨h1, h2⟩ := step_gHdr su (hl.mono' su hjb) hs ⟨hg, hlt⟩
        (a := I'.card - 2) (hal h (I'.card - 2) (by omega)) I' (by omega) hI'mem (by omega)
      exact ⟨_, h1, h2⟩
    · have hI'eq : I' = {b + x + 1} := by
        rw [hI']
        have : (Finset.Ico b (b + x + 1)).filter (fun i => keep (ν i)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi hk
          have := Finset.mem_Ico.mp hi
          exact hg (hG.mpr ⟨i, this.1, by omega, hk⟩)
        rw [this, Finset.empty_union]
      obtain ⟨h1, h2⟩ := step_plainHdr' su hl (show j ≤ b + x + 1 by omega) hs
        (fun hgg => hg hgg.1)
      refine ⟨_, h1, ?_⟩
      rw [h2, hI'eq]
      simp
  obtain ⟨h1, hl1, hs1⟩ := hdr
  have hsup' : (I'.image ν).sup id = ν (b + x + 1) := by rw [← hQ']; exact hsupQ
  have hpos := su.pos b
  have hlt' : ν b < ν (b + x + 1) := su.mono (by omega)
  have key := play_digits su hl1 hs1 (ν b) (by simpa using hpos) (by rw [hsup']; exact hlt')
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      right
      exact su.mono.monotone (hI'mem i hi).1)
  refine ⟨_, key.1, ?_⟩
  rw [key.2, hQ']
  have hs0 : ((Finset.Ico b (b + x + 2)).image ν).sup id = ν (b + x + 1) :=
    sup_image_Ico su.mono b (x + 1)
  have hmem : ν b ∈ I'.image ν ↔ keep (ν b) := by
    rw [← hQ', mem_restr, hs0]
    constructor
    · rintro (⟨-, hk⟩ | he)
      · exact hk
      · exact absurd he (ne_of_lt hlt')
    · intro hk
      exact Or.inl ⟨Finset.mem_image.mpr ⟨b, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩, hk⟩
  simp only [List.length_nil, Nat.sub_zero, List.nil_append, hmem]

/-- The view of a canonical state in a game in which only the marks in `M` are made. -/
def ind (M : Finset (ℕ × ℕ)) (c : TS) : TS :=
  ⟨c.root.map (fun P => restr P (fun p => p ∈ M.image Prod.fst)), c.words,
   c.hdr.map (fun Q => restr Q (fun q => (c.words.length + 1, q) ∈ M)), c.cur⟩

/-- Well-formed canonical states. -/
def TS.WF (c : TS) : Prop :=
  match c.root, c.hdr with
  | none, hd => hd = none ∧ c.words = [] ∧ c.cur = []
  | some P, none => c.words.length = P.sup id
  | some P, some Q => c.words.length + 1 ∈ P ∧ c.words.length + 1 < P.sup id ∧
      c.cur.length ∈ Q ∧ c.cur.length < Q.sup id

theorem cell_K2 (ν : ℕ → ℕ) (P : Finset ℕ) (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ)
    (x b : ℕ) (h : nxt Q cur.length < Q.sup id) :
    cell ν ⟨some P, ws, some Q, cur⟩ x b =
      (⟨some P, ws, some Q, cur ++ dg ν b (nxt Q cur.length - cur.length)⟩,
        b + (nxt Q cur.length - cur.length)) := by
  simp [cell, h]

theorem cell_K1 (ν : ℕ → ℕ) (P : Finset ℕ) (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ)
    (x b : ℕ) (h1 : ¬ nxt Q cur.length < Q.sup id) (h2 : nxt P (ws.length + 1) < P.sup id) :
    cell ν ⟨some P, ws, some Q, cur⟩ x b =
      (⟨some P,
          ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
            fillWords ν (b + (Q.sup id - cur.length)) (nxt P (ws.length + 1) - (ws.length + 1) - 1),
          some ((Finset.Ico
            (fillEnd ν (b + (Q.sup id - cur.length)) (nxt P (ws.length + 1) - (ws.length + 1) - 1))
            (fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 2)).image ν),
          dg ν (fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 2)
            (ν (fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1)))⟩,
          fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 2 +
            ν (fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1))) := by
  simp [cell, h1, h2]

theorem cell_K3 (ν : ℕ → ℕ) (P : Finset ℕ) (ws : List (List ℕ)) (Q : Finset ℕ) (cur : List ℕ)
    (x b : ℕ) (h1 : ¬ nxt Q cur.length < Q.sup id) (h2 : ¬ nxt P (ws.length + 1) < P.sup id) :
    cell ν ⟨some P, ws, some Q, cur⟩ x b =
      (⟨some P,
          ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
            fillWords ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1) ++
            [dg ν (fillEnd ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1) + 1)
              (ν (fillEnd ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1)))],
          none, []⟩,
          fillEnd ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1) + 1 +
            ν (fillEnd ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1))) := by
  simp [cell, h1, h2]

theorem cell_K0 (ν : ℕ → ℕ) (x b : ℕ) :
    cell ν {} x b =
      (⟨some ((Finset.Ico b (b + x + 2)).image ν), fillWords ν (b + x + 2) (ν b - 1),
        some ((Finset.Ico (fillEnd ν (b + x + 2) (ν b - 1))
          (fillEnd ν (b + x + 2) (ν b - 1) + 2)).image ν),
        dg ν (fillEnd ν (b + x + 2) (ν b - 1) + 2) (ν (fillEnd ν (b + x + 2) (ν b - 1)))⟩,
      fillEnd ν (b + x + 2) (ν b - 1) + 2 + ν (fillEnd ν (b + x + 2) (ν b - 1))) := by
  simp [cell]

/-- The state of the game after a canonical cell that is not the first cell of its tree. -/
def cellOut (adj : Model → Model → Bool) (M : Finset (ℕ × ℕ)) (io : Bool) (o : TS) (t : Bool)
    (c' : TS) : St :=
  if c'.hdr = none then (St.q io (ind M c') o t).afterComplete adj
  else if (c'.words.length + 1, c'.cur.length) ∈ M then (St.q io (ind M c') o t).afterMark
  else St.q io (ind M c') o t

theorem ind_mk (M : Finset (ℕ × ℕ)) (P Q : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    ind M ⟨some P, ws, some Q, cur⟩ =
      ⟨some (restr P (fun p => p ∈ M.image Prod.fst)), ws,
        some (restr Q (fun q => (ws.length + 1, q) ∈ M)), cur⟩ := rfl

theorem ind_mk_none (M : Finset (ℕ × ℕ)) (P : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    ind M ⟨some P, ws, none, cur⟩ =
      ⟨some (restr P (fun p => p ∈ M.image Prod.fst)), ws, none, cur⟩ := rfl

theorem cellOut_inWord (adj : Model → Model → Bool) (M : Finset (ℕ × ℕ)) (io : Bool) (o : TS)
    (t : Bool) (P Q : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    cellOut adj M io o t ⟨some P, ws, some Q, cur⟩ =
      if (ws.length + 1, cur.length) ∈ M then
        (St.q io (ind M ⟨some P, ws, some Q, cur⟩) o t).afterMark
      else St.q io (ind M ⟨some P, ws, some Q, cur⟩) o t := by
  simp [cellOut]

theorem cellOut_done (adj : Model → Model → Bool) (M : Finset (ℕ × ℕ)) (io : Bool) (o : TS)
    (t : Bool) (P : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    cellOut adj M io o t ⟨some P, ws, none, cur⟩ =
      (St.q io (ind M ⟨some P, ws, none, cur⟩) o t).afterComplete adj := by
  simp [cellOut]

/-- A cell of a tree that is inside a word. -/
theorem cell_play (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    (M : Finset (ℕ × ℕ)) {P Q : Finset ℕ} {ws : List (List ℕ)} {cur : List ℕ}
    (hwf : TS.WF ⟨some P, ws, some Q, cur⟩) (x b : ℕ) (hxb : x ≤ b)
    (hM : ∀ Q', (cell ν ⟨some P, ws, some Q, cur⟩ x b).1.hdr = some Q' → ∀ q,
      ((cell ν ⟨some P, ws, some Q, cur⟩ x b).1.words.length + 1, q) ∈ M →
        q ∈ Q' ∧ q < Q'.sup id)
    {h : Hist} (hl : Lev adj al ν b h) {io : Bool} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io (ind M ⟨some P, ws, some Q, cur⟩) o t) :
    (cell ν ⟨some P, ws, some Q, cur⟩ x b).1.WF ∧
    ∃ h', Lev adj al ν (cell ν ⟨some P, ws, some Q, cur⟩ x b).2 h' ∧
      stOf adj h' = cellOut adj M io o t (cell ν ⟨some P, ws, some Q, cur⟩ x b).1 := by
  obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : ws.length + 1 ∈ P ∧ ws.length + 1 < P.sup id ∧
      cur.length ∈ Q ∧ cur.length < Q.sup id := hwf
  rw [ind_mk] at hs
  obtain ⟨hn1, hn2, hn3⟩ := nxt_spec hcQ
  by_cases h1 : nxt Q cur.length < Q.sup id
  · -- a digit cell
    rw [cell_K2 ν P ws Q cur x b h1]
    have hadd : cur.length + (nxt Q cur.length - cur.length) = nxt Q cur.length := by omega
    refine ⟨?_, ?_⟩
    · change _ ∧ _ ∧ _ ∧ _
      simp only [List.length_append, dg_length, hadd]
      exact ⟨hwP, hwlt, hn1, h1⟩
    · have key := play_digits su hl hs (nxt Q cur.length) hn2 (by rw [sup_restr]; exact h1)
        (by
          intro y hy
          rcases mem_restr.mp hy with ⟨hyQ, -⟩ | rfl
          · exact hn3 y hyQ
          · exact Or.inr (nxt_le_sup _ _))
      refine ⟨_, key.1, ?_⟩
      rw [key.2]
      have hiff : nxt Q cur.length ∈ restr Q (fun q => (ws.length + 1, q) ∈ M) ↔
          (ws.length + 1, nxt Q cur.length) ∈ M := by
        rw [mem_restr]
        constructor
        · rintro (⟨-, hk⟩ | he)
          · exact hk
          · omega
        · exact fun hk => Or.inl ⟨hn1, hk⟩
      rw [cellOut_inWord, ind_mk]
      simp only [List.length_append, dg_length, hadd, hiff]
  · -- the current word is finished
    have hQno : ∀ y ∈ restr Q (fun q => (ws.length + 1, q) ∈ M),
        y ≤ cur.length ∨ y = (restr Q (fun q => (ws.length + 1, q) ∈ M)).sup id := by
      intro y hy
      rw [sup_restr]
      rcases mem_restr.mp hy with ⟨hyQ, -⟩ | rfl
      · rcases hn3 y hyQ with h3 | h3
        · exact Or.inl h3
        · have := Finset.le_sup (f := id) hyQ
          simp only [id] at this
          right
          omega
      · exact Or.inr rfl
    obtain ⟨hl1, hs1⟩ := run_to_end su hl hs (by rw [sup_restr]; exact hcQ) hQno
      (by rw [sup_restr]; omega)
    rw [sup_restr] at hl1 hs1
    obtain ⟨hp1, hp2, hp3⟩ := nxt_spec hwlt
    have hlen1 : (ws ++ [cur ++ dg ν b (Q.sup id - cur.length)]).length = ws.length + 1 := by simp
    by_cases h2 : nxt P (ws.length + 1) < P.sup id
    · -- a new split word
      rw [cell_K1 ν P ws Q cur x b h1 h2] at hM ⊢
      obtain ⟨hl2, hs2⟩ := fill_run su (nxt P (ws.length + 1) - (ws.length + 1) - 1) hl1 hs1
        (by
          intro i hi1 hi2 hi
          rw [hlen1] at hi1 hi2
          rcases mem_restr.mp hi with ⟨hiP, -⟩ | rfl
          · rcases hp3 i hiP with h3 | h3 <;> omega
          · omega)
        (by rw [hlen1, sup_restr]; omega)
      have hlen2 : (ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
          fillWords ν (b + (Q.sup id - cur.length))
            (nxt P (ws.length + 1) - (ws.length + 1) - 1)).length + 1 = nxt P (ws.length + 1) := by
        simp only [List.length_append, fillWords_length, List.length_singleton]
        omega
      have hbb : b ≤ fillEnd ν (b + (Q.sup id - cur.length))
          (nxt P (ws.length + 1) - (ws.length + 1) - 1) :=
        le_trans (by omega) (le_fillEnd ν _ _)
      have hsupc : ((Finset.Ico
          (fillEnd ν (b + (Q.sup id - cur.length)) (nxt P (ws.length + 1) - (ws.length + 1) - 1))
          (fillEnd ν (b + (Q.sup id - cur.length))
            (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 2)).image ν).sup id =
          ν (fillEnd ν (b + (Q.sup id - cur.length))
            (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 1) :=
        sup_image_Ico su.mono (fillEnd ν (b + (Q.sup id - cur.length))
          (nxt P (ws.length + 1) - (ws.length + 1) - 1)) (x + 1)
      obtain ⟨h3, hl3, hs3⟩ := play_newWord su hl2 hs2 (by rw [hlen2, sup_restr]; exact h2)
        (fillEnd ν (b + (Q.sup id - cur.length)) (nxt P (ws.length + 1) - (ws.length + 1) - 1))
        x le_rfl
        (fun q => ((ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
          fillWords ν (b + (Q.sup id - cur.length))
            (nxt P (ws.length + 1) - (ws.length + 1) - 1)).length + 1, q) ∈ M)
        (by
          rw [hlen2]
          constructor
          · intro hmem
            rcases mem_restr.mp hmem with ⟨-, hk⟩ | he
            · obtain ⟨⟨p', q⟩, hpq, hfst⟩ := Finset.mem_image.mp hk
              simp only at hfst
              subst hfst
              obtain ⟨hq1, hq2⟩ := hM _ rfl q (by simp only; rw [hlen2]; exact hpq)
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq1
              have hi' := Finset.mem_Ico.mp hi
              rw [hsupc] at hq2
              have := su.mono.lt_iff_lt.mp hq2
              exact ⟨i, hi'.1, by omega, hpq⟩
            · omega
          · rintro ⟨i, -, -, hk⟩
            exact mem_restr.mpr (Or.inl ⟨hp1, Finset.mem_image.mpr ⟨_, hk, rfl⟩⟩))
        (fun h' a ha => hal _ h' a (by omega))
      refine ⟨?_, h3, hl3, ?_⟩
      · change _ ∧ _ ∧ _ ∧ _
        refine ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact h2, ?_, ?_⟩
        · simp only [dg_length]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
        · simp only [dg_length]
          rw [hsupc]
          exact su.mono (by omega)
      · rw [hs3, cellOut_inWord, ind_mk]
        simp only [dg_length]
    · -- the last cell
      rw [cell_K3 ν P ws Q cur x b h1 h2]
      have hsupP : nxt P (ws.length + 1) = P.sup id :=
        le_antisymm (nxt_le_sup _ _) (not_lt.mp h2)
      obtain ⟨hl2, hs2⟩ := fill_run su (P.sup id - (ws.length + 1) - 1) hl1 hs1
        (by
          intro i hi1 hi2 hi
          rw [hlen1] at hi1 hi2
          rcases mem_restr.mp hi with ⟨hiP, -⟩ | rfl
          · rcases hp3 i hiP with h3 | h3 <;> omega
          · omega)
        (by rw [hlen1, sup_restr]; omega)
      have hlen2 : (ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
          fillWords ν (b + (Q.sup id - cur.length)) (P.sup id - (ws.length + 1) - 1)).length + 1 =
            P.sup id := by
        simp only [List.length_append, fillWords_length, List.length_singleton]
        omega
      obtain ⟨hl3, hs3⟩ := step_lastWord su hl2 hs2 (by rw [hlen2, sup_restr])
      refine ⟨?_, _, hl3, ?_⟩
      · change (_ : ℕ) = _
        simp only [List.length_append, List.length_singleton] at hlen2 ⊢
        omega
      · rw [hs3, cellOut_done, ind_mk_none]

/-- The index set of the root chunk in the game in which only the marks in `M` are made. -/
def rootIdx (ν : ℕ → ℕ) (M : Finset (ℕ × ℕ)) (x b : ℕ) : Finset ℕ :=
  ((Finset.Ico b (b + x + 1)).filter (fun i => ν i ∈ M.image Prod.fst)) ∪ {b + x + 1}

theorem rootIdx_image (su : Setup adj al ν) (M : Finset (ℕ × ℕ)) (x b : ℕ) :
    restr ((Finset.Ico b (b + x + 2)).image ν) (fun p => p ∈ M.image Prod.fst) =
      (rootIdx ν M x b).image ν :=
  restr_image_Ico su.mono b (x + 1) (fun p => p ∈ M.image Prod.fst)

theorem rootIdx_mem (ν : ℕ → ℕ) (M : Finset (ℕ × ℕ)) (x b : ℕ) :
    ∀ i ∈ rootIdx ν M x b, b ≤ i ∧ i < b + x + 2 := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    omega
  · have := Finset.mem_singleton.mp hi
    omega

theorem rootIdx_card_le (ν : ℕ → ℕ) (M : Finset (ℕ × ℕ)) (x b : ℕ) :
    (rootIdx ν M x b).card ≤ x + 2 := by
  calc (rootIdx ν M x b).card ≤ (Finset.Ico b (b + x + 2)).card :=
        Finset.card_le_card (fun i hi => Finset.mem_Ico.mpr (rootIdx_mem ν M x b i hi))
    _ = x + 2 := by simp; omega

theorem rootIdx_card_pos (ν : ℕ → ℕ) (M : Finset (ℕ × ℕ)) (x b : ℕ) :
    1 ≤ (rootIdx ν M x b).card :=
  Finset.card_pos.mpr ⟨b + x + 1, Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩

/-- The first cell of a tree after its root chunk. -/
theorem cell0_rest (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    (M : Finset (ℕ × ℕ)) (x b : ℕ)
    (hM : ∀ Q', (cell ν {} x b).1.hdr = some Q' → ∀ q,
      ((cell ν {} x b).1.words.length + 1, q) ∈ M → q ∈ Q' ∧ q < Q'.sup id)
    {h : Hist} (hl : Lev adj al ν (b + x + 2) h) {io : Bool} {o : TS} {t : Bool}
    (hs : stOf adj h = St.q io ⟨some (restr ((Finset.Ico b (b + x + 2)).image ν)
      (fun p => p ∈ M.image Prod.fst)), [], none, []⟩ o t) :
    (cell ν {} x b).1.WF ∧
    ∃ h', Lev adj al ν (cell ν {} x b).2 h' ∧
      stOf adj h' = cellOut adj M io o t (cell ν {} x b).1 := by
  rw [cell_K0] at hM ⊢
  have hpos := su.pos b
  have hsupP : ((Finset.Ico b (b + x + 2)).image ν).sup id = ν (b + x + 1) :=
    sup_image_Ico su.mono b (x + 1)
  have hlt : ν b < ν (b + x + 1) := su.mono (by omega)
  obtain ⟨hl2, hs2⟩ := fill_run su (ν b - 1) hl hs
    (by
      intro i hi1 hi2 hi
      simp only [List.length_nil] at hi1 hi2
      rcases mem_restr.mp hi with ⟨hiP, -⟩ | rfl
      · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hiP
        have := su.mono.monotone (Finset.mem_Ico.mp hi').1
        omega
      · rw [hsupP] at hi2
        omega)
    (by rw [sup_restr, hsupP]; simp only [List.length_nil]; omega)
  simp only [List.nil_append] at hs2
  have hlen : (fillWords ν (b + x + 2) (ν b - 1)).length + 1 = ν b := by
    rw [fillWords_length]; omega
  have hsupc : ((Finset.Ico (fillEnd ν (b + x + 2) (ν b - 1))
      (fillEnd ν (b + x + 2) (ν b - 1) + 2)).image ν).sup id =
        ν (fillEnd ν (b + x + 2) (ν b - 1) + 1) :=
    sup_image_Ico su.mono (fillEnd ν (b + x + 2) (ν b - 1)) 1
  have hbb : b ≤ fillEnd ν (b + x + 2) (ν b - 1) := le_trans (by omega) (le_fillEnd ν _ _)
  obtain ⟨h3, hl3, hs3⟩ := play_newWord su hl2 hs2 (by rw [hlen, sup_restr, hsupP]; exact hlt)
    (fillEnd ν (b + x + 2) (ν b - 1)) 0 le_rfl
    (fun q => ((fillWords ν (b + x + 2) (ν b - 1)).length + 1, q) ∈ M)
    (by
      rw [hlen]
      constructor
      · intro hmem
        rcases mem_restr.mp hmem with ⟨-, hk⟩ | he
        · obtain ⟨⟨p', q⟩, hpq, hfst⟩ := Finset.mem_image.mp hk
          simp only at hfst
          subst hfst
          obtain ⟨hq1, hq2⟩ := hM _ rfl q (by simp only; rw [hlen]; exact hpq)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq1
          have hi' := Finset.mem_Ico.mp hi
          rw [hsupc] at hq2
          have := su.mono.lt_iff_lt.mp hq2
          exact ⟨i, hi'.1, by omega, hpq⟩
        · rw [hsupP] at he
          omega
      · rintro ⟨i, -, -, hk⟩
        exact mem_restr.mpr (Or.inl ⟨Finset.mem_image.mpr
          ⟨b, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩, Finset.mem_image.mpr ⟨_, hk, rfl⟩⟩))
    (fun h' a ha => hal _ h' a (by omega))
  simp only [Nat.add_zero] at hl3 hs3
  refine ⟨?_, h3, hl3, ?_⟩
  · change _ ∧ _ ∧ _ ∧ _
    refine ⟨by rw [hlen]; exact Finset.mem_image.mpr ⟨b, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      rfl⟩,
      by rw [hlen, hsupP]; exact hlt, ?_, ?_⟩
    · simp only [dg_length]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · simp only [dg_length]
      rw [hsupc]
      exact su.mono (by omega)
  · rw [hs3, cellOut_inWord, ind_mk]
    simp only [dg_length]

/-- The first cell of the first tree. -/
theorem cell0_play_F (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    (M : Finset (ℕ × ℕ)) (x b : ℕ) (hxb : x ≤ b) (io : Bool)
    (hio : io = true → 2 ≤ (rootIdx ν M x b).card)
    (hM : ∀ Q', (cell ν {} x b).1.hdr = some Q' → ∀ q,
      ((cell ν {} x b).1.words.length + 1, q) ∈ M → q ∈ Q' ∧ q < Q'.sup id) :
    (cell ν {} x b).1.WF ∧
    ∃ h', Lev adj al ν (cell ν {} x b).2 h' ∧
      stOf adj h' = cellOut adj M io {} false (cell ν {} x b).1 := by
  have hc1 := rootIdx_card_pos ν M x b
  have hc2 := rootIdx_card_le ν M x b
  obtain ⟨hl1, hs1⟩ := step_rootF (adj := adj) su (j := b) (j' := b + x + 2) io
    ((rootIdx ν M x b).card - 1)
    (by
      rintro ⟨h1, h2⟩
      have := hio h1
      omega)
    (hal b [] _ (by cases io <;> simp <;> omega))
    (rootIdx ν M x b) (by omega) (rootIdx_mem ν M x b) (by omega)
  rw [← rootIdx_image su] at hl1 hs1
  exact cell0_rest su hal M x b hM hl1 hs1

/-- The first cell of the second tree, when the test after its root chunk succeeds. -/
theorem cell0_play_S (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    (M : Finset (ℕ × ℕ)) (x b : ℕ) (hxb : x ≤ b)
    (hM : ∀ Q', (cell ν {} x b).1.hdr = some Q' → ∀ q,
      ((cell ν {} x b).1.words.length + 1, q) ∈ M → q ∈ Q' ∧ q < Q'.sup id)
    {h : Hist} (hl : Lev adj al ν b h) {io : Bool} {o : TS}
    (hs : stOf adj h = St.q io {} o true)
    (hroot : (St.q io ⟨some (restr ((Finset.Ico b (b + x + 2)).image ν)
        (fun p => p ∈ M.image Prod.fst)), [], none, []⟩ o true).afterRoot =
      St.q io ⟨some (restr ((Finset.Ico b (b + x + 2)).image ν)
        (fun p => p ∈ M.image Prod.fst)), [], none, []⟩ o true) :
    (cell ν {} x b).1.WF ∧
    ∃ h', Lev adj al ν (cell ν {} x b).2 h' ∧
      stOf adj h' = cellOut adj M io o true (cell ν {} x b).1 := by
  have hc1 := rootIdx_card_pos ν M x b
  have hc2 := rootIdx_card_le ν M x b
  obtain ⟨hl1, hs1⟩ := step_rootS su hl hs (a := (rootIdx ν M x b).card - 1)
    (hal b h _ (by omega)) (rootIdx ν M x b) (by omega) (rootIdx_mem ν M x b)
    (j' := b + x + 2) (by omega)
  rw [← rootIdx_image su] at hl1 hs1
  rw [hroot] at hs1
  exact cell0_rest su hal M x b hM hl1 hs1

end Plays

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- Level positions of plays in which the architect follows the strategy `σ`. -/
abbrev BL (adj : Model → Model → Bool) (σ : Hist → ℕ) (ν : ℕ → ℕ) (j : ℕ) (h : Hist) : Prop :=
  Lev adj (fun _ h => {σ h}) ν j h

/-- The architect wins every level play with the strategy `σ`. -/
structure BSetup (adj : Model → Model → Bool) (σ : Hist → ℕ) (ν : ℕ → ℕ) : Prop where
  su : Setup adj (fun _ h => {σ h}) ν
  win : ∀ (j : ℕ) (h : Hist) (c : Bool), BL adj σ ν j h → (stOf adj h).kind = .done c → c = true

section Events

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

theorem BSetup.not_fin (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {a o : TS} {t : Bool} (hs : stOf adj h = St.fin io a o t false) : False := by
  have := bs.win j h false hl (by rw [hs, St.kind_fin])
  cases this

/-- A mark made in a level play passes the consistency test. -/
theorem mark_ok (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} {t : Bool} (hs : stOf adj h = (St.q io a o t).afterMark) :
    ¬ o.complete ∧ (o.root = none ∨ St.checkQ io t a o) ∧ stOf adj h = St.q io o a (!t) := by
  rw [St.q_afterMark] at hs
  by_cases hc : o.complete
  · rw [ite_eq_left hc] at hs
    exact (bs.not_fin hl hs).elim
  · rw [ite_eq_right hc] at hs
    by_cases hr : o.root = none
    · rw [ite_eq_left hr] at hs
      exact ⟨hc, Or.inl hr, hs⟩
    · rw [ite_eq_right hr] at hs
      by_cases hk : St.checkQ io t a o
      · rw [ite_eq_left hk] at hs
        exact ⟨hc, Or.inr hk, hs⟩
      · rw [ite_eq_right hk] at hs
        exact (bs.not_fin hl hs).elim

/-- A root chunk of the second tree played in a level play passes the consistency test. -/
theorem root_ok (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o true).afterRoot) :
    (if o.complete then a.exh else St.checkAt io false o a) ∧ stOf adj h = St.q io a o true := by
  rw [St.q_afterRoot, ite_eq_left rfl] at hs
  by_cases hc : o.complete
  · rw [ite_eq_left hc] at hs ⊢
    by_cases he : a.exh
    · rw [ite_eq_left he] at hs
      exact ⟨he, hs⟩
    · rw [ite_eq_right he] at hs
      exact (bs.not_fin hl hs).elim
  · rw [ite_eq_right hc] at hs ⊢
    by_cases hk : St.checkAt io false o a
    · rw [ite_eq_left hk] at hs
      exact ⟨hk, hs⟩
    · rw [ite_eq_right hk] at hs
      exact (bs.not_fin hl hs).elim

/-- The completion of a tree in a level play. -/
theorem complete_ok (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} {t : Bool} (hs : stOf adj h = (St.q io a o t).afterComplete adj) :
    (o.complete → adj (ofWords (if t then o else a).words)
      (ofWords (if t then a else o).words) = true) ∧
    (¬ o.complete → stOf adj h = St.q io o a (!t)) := by
  rw [St.q_afterComplete] at hs
  constructor
  · intro hc
    rw [ite_eq_left hc] at hs
    exact bs.win j h _ hl (by rw [hs, St.kind_fin])
  · intro hc
    rw [ite_eq_right hc] at hs
    exact hs

end Events

/-- A tree under construction together with its views in two games. -/
structure TV where
  PA : Finset ℕ
  PB : Finset ℕ
  ws : List (List ℕ)
  hd : Option (Finset ℕ × Finset ℕ)
  cur : List ℕ

namespace TV

/-- The view in the first game. -/
def A (v : TV) : TS := ⟨some v.PA, v.ws, v.hd.map Prod.fst, v.cur⟩

/-- The view in the second game. -/
def B (v : TV) : TS := ⟨some v.PB, v.ws, v.hd.map Prod.snd, v.cur⟩

/-- Exchange the two games. -/
def swap (v : TV) : TV := ⟨v.PB, v.PA, v.ws, v.hd.map Prod.swap, v.cur⟩

@[simp] theorem swap_A (v : TV) : v.swap.A = v.B := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd <;> rfl

@[simp] theorem swap_B (v : TV) : v.swap.B = v.A := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd <;> rfl

/-- The index of the last started word. -/
def w0 (v : TV) : ℕ := v.ws.length + (if v.hd = none then 0 else 1)

/-- The regularity conditions under which the tree can be advanced to its next mark of the
first game: marks of the second game come no earlier than the last marks of the first. -/
structure Reg (v : TV) : Prop where
  n_eq : v.PA.sup id = v.PB.sup id
  inword : ∀ QA QB, v.hd = some (QA, QB) →
    QA.sup id = QB.sup id ∧ v.cur.length < QA.sup id ∧ v.ws.length + 1 < v.PA.sup id
  start : v.hd = none → v.cur = []
  root_ord : ∀ y ∈ v.PB, y ≤ v.w0 ∨ y = v.PB.sup id ∨ ∀ p ∈ v.PA, p < v.PA.sup id → p ≤ y
  hdr_ord : ∀ QA QB, v.hd = some (QA, QB) → ∀ y ∈ QB,
    y ≤ v.cur.length ∨ y = QB.sup id ∨ ∀ a ∈ QA, a < QA.sup id → a ≤ y
  last : ∀ QA QB, v.hd = some (QA, QB) → (∃ y ∈ QB, v.cur.length < y ∧ y < QB.sup id) →
    ∀ p ∈ v.PA, p ≤ v.ws.length + 1 ∨ p = v.PA.sup id
  lt : v.ws.length < v.PA.sup id

/-- No pending position is a mark of both games. -/
def NoB (v : TV) : Prop :=
  (∀ QA QB, v.hd = some (QA, QB) → ∀ y ∈ QB, v.cur.length < y → y < QB.sup id → y ∉ QA) ∧
  (∀ p ∈ v.PA, v.w0 < p → p < v.PA.sup id → p ∉ v.PB)

/-- The pattern of the split words created for both games. -/
def Junc (v : TV) : Prop :=
  ∀ QA QB, v.hd = some (QA, QB) → v.ws.length + 1 ∈ v.PA ∧
    (v.ws.length + 1 ∈ v.PB → ∀ x ∈ QA, x < QA.sup id →
      (∀ a ∈ QA, a < QA.sup id → a ≤ x) → x ∈ QB) ∧
    (v.ws.length + 1 ∉ v.PB → ∀ y ∈ QB, y = QB.sup id)

/-- The facts about a tree that persist while it is advanced. -/
structure Keep (v v' : TV) : Prop where
  pa : v'.PA = v.PA
  pb : v'.PB = v.PB
  nob : v.NoB → v'.NoB
  junc : v.Junc → v'.Junc
  bexh : v.B.exh → v'.B.exh
  nbexh : v.NoB → v'.B.exh → v.B.exh

theorem Keep.refl (v : TV) : v.Keep v := ⟨rfl, rfl, id, id, id, fun _ => id⟩

theorem Keep.trans {v v' v'' : TV} (h : v.Keep v') (h' : v'.Keep v'') : v.Keep v'' :=
  ⟨h'.pa.trans h.pa, h'.pb.trans h.pb, fun x => h'.nob (h.nob x),
    fun x => h'.junc (h.junc x), fun x => h'.bexh (h.bexh x),
    fun hn x => h.nbexh hn (h'.nbexh (h.nob hn) x)⟩

@[simp] theorem swap_w0 (v : TV) : v.swap.w0 = v.w0 := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd <;> rfl

theorem A_exh_iff (v : TV) : v.A.exh ↔
    (∀ p ∈ v.PA, p ≤ v.w0 ∨ p = v.PA.sup id) ∧
      (∀ QA QB, v.hd = some (QA, QB) → ∀ q ∈ QA, q ≤ v.cur.length ∨ q = QA.sup id) := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none => simp [TV.A, TV.w0, TS.exh, TS.wi, TS.n, TS.m]
  | some QQ =>
    obtain ⟨QA, QB⟩ := QQ
    simp [TV.A, TV.w0, TS.exh, TS.wi, TS.n, TS.m]

/-- After the first game is exhausted the two games may be exchanged. -/
theorem Reg.swap_of_exh {v : TV} (hreg : v.Reg) (hex : v.A.exh) : v.swap.Reg := by
  rw [A_exh_iff] at hex
  obtain ⟨hex1, hex2⟩ := hex
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  have hn : PA.sup id = PB.sup id := hreg.n_eq
  refine ⟨hn.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro QA' QB' he
    cases hd with
    | none => cases he
    | some QQ =>
      obtain ⟨QA, QB⟩ := QQ
      cases he
      obtain ⟨h1, h2, h3⟩ : QA.sup id = QB.sup id ∧ cur.length < QA.sup id ∧
        ws.length + 1 < PA.sup id := hreg.inword QA QB rfl
      refine ⟨h1.symm, ?_, ?_⟩
      · change cur.length < QB.sup id
        rw [← h1]
        exact h2
      · change ws.length + 1 < PB.sup id
        rw [← hn]
        exact h3
  · intro he
    cases hd with
    | none => exact hreg.start rfl
    | some QQ => cases he
  · intro y hy
    rw [swap_w0]
    rcases hex1 y hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro QA' QB' he y hy
    cases hd with
    | none => cases he
    | some QQ =>
      obtain ⟨QA, QB⟩ := QQ
      cases he
      rcases hex2 QA QB rfl y hy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · intro QA' QB' he hpend
    cases hd with
    | none => cases he
    | some QQ =>
      obtain ⟨QA, QB⟩ := QQ
      cases he
      obtain ⟨y, hy, hy1, hy2⟩ := hpend
      rcases hex2 QA QB rfl y hy with h | h
      · exact absurd hy1 (not_lt.mpr h)
      · exact absurd hy2 (by rw [h]; exact lt_irrefl _)
  · change ws.length < PB.sup id
    rw [← hn]
    exact hreg.lt

/-- After the first game is exhausted no position is a mark of both games. -/
theorem nob_swap_of_exh {v : TV} (hreg : v.Reg) (hex : v.A.exh) : v.swap.NoB := by
  rw [A_exh_iff] at hex
  obtain ⟨hex1, hex2⟩ := hex
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  have hn : PA.sup id = PB.sup id := hreg.n_eq
  refine ⟨?_, ?_⟩
  · intro QA' QB' he y hy hy1 hy2
    cases hd with
    | none => cases he
    | some QQ =>
      obtain ⟨QA, QB⟩ := QQ
      cases he
      rcases hex2 QA QB rfl y hy with h | h
      · exact absurd hy1 (not_lt.mpr h)
      · exact absurd hy2 (by rw [h]; exact lt_irrefl _)
  · intro p _ hp1 hp2 hp
    have hp1' : (TV.mk PA PB ws hd cur).w0 < p := by
      rw [swap_w0] at hp1
      exact hp1
    have hp2' : p < PB.sup id := hp2
    rcases hex1 p hp with h | h
    · exact absurd hp1' (not_lt.mpr h)
    · have h' : p = PA.sup id := h
      omega

end TV

/-- The last split word of the first game is a split word of the second game. -/
def Mrg (PA PB : Finset ℕ) : Prop :=
  ∀ p ∈ PA, p < PA.sup id → (∀ p' ∈ PA, p' < PA.sup id → p' ≤ p) → p ∈ PB

end OrdinalPartition

end

section

namespace OrdinalPartition

theorem sup_image_top {ν : ℕ → ℕ} (hν : StrictMono ν) (S : Finset ℕ) (top : ℕ)
    (h : ∀ i ∈ S, i < top) : ((S ∪ {top}).image ν).sup id = ν top := by
  apply le_antisymm
  · apply Finset.sup_le
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hν (h i hi)).le
    · rw [Finset.mem_singleton.mp hi]
      exact le_rfl
  · exact Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨top, Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)),
        rfl⟩)

theorem TS.exh_mk' (P Q : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    TS.exh ⟨some P, ws, some Q, cur⟩ ↔
      (∀ p ∈ P, p ≤ ws.length + 1 ∨ p = P.sup id) ∧ (∀ q ∈ Q, q ≤ cur.length ∨ q = Q.sup id) := by
  simp [TS.exh, TS.wi, TS.n, TS.m]

theorem TS.exh_mk_none' (P : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    TS.exh ⟨some P, ws, none, cur⟩ ↔ (∀ p ∈ P, p ≤ ws.length ∨ p = P.sup id) := by
  simp [TS.exh, TS.wi, TS.n, TS.m]

section Advance

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- From the start of a word, the tree runs to the first mark of its next split word of the
first game. If that word is also a split word of the second game, the marks of the second
game start at the last mark of the first game. -/
theorem adv_new (bs : BSetup adj σ ν) {PA PB : Finset ℕ} {ws : List (List ℕ)}
    (hsup : PA.sup id = PB.sup id) (hp : ∃ p ∈ PA, ws.length < p ∧ p ≠ PA.sup id)
    (hBord : ∀ y ∈ PB, y ≤ ws.length ∨ y = PB.sup id ∨ ∀ p ∈ PA, p < PA.sup id → p ≤ y)
    {j : ℕ} {hA hB : Hist} (hlA : BL adj σ ν j hA) (hlB : BL adj σ ν j hB)
    {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj hA = St.q io ⟨some PA, ws, none, []⟩ oA tA)
    (hsB : stOf adj hB = St.q io ⟨some PB, ws, none, []⟩ oB tB) :
    ∃ (ws' : List (List ℕ)) (QA QB : Finset ℕ) (cur' : List ℕ) (j' : ℕ) (hA' hB' : Hist),
      BL adj σ ν j' hA' ∧ BL adj σ ν j' hB' ∧
      TV.Reg ⟨PA, PB, ws', some (QA, QB), cur'⟩ ∧ ws'.length + 1 = nxt PA ws.length ∧
      TV.Junc ⟨PA, PB, ws', some (QA, QB), cur'⟩ ∧
      stOf adj hA' = (St.q io ⟨some PA, ws', some QA, cur'⟩ oA tA).afterMark ∧
      ((TS.exh ⟨some PA, ws', some QA, cur'⟩ ∧
          stOf adj hB' = (St.q io ⟨some PB, ws', some QB, cur'⟩ oB tB).afterMark) ∨
        stOf adj hB' = St.q io ⟨some PB, ws', some QB, cur'⟩ oB tB) ∧
      (nxt PA ws.length ∉ PB → (∀ y ∈ QB, y = QB.sup id) ∧
        stOf adj hB' = St.q io ⟨some PB, ws', some QB, cur'⟩ oB tB) ∧
      (TS.exh ⟨some PA, ws', some QA, cur'⟩ → Mrg PA PB →
        stOf adj hB' = (St.q io ⟨some PB, ws', some QB, cur'⟩ oB tB).afterMark) ∧ j ≤ j' := by
  classical
  have su := bs.su
  obtain ⟨p0, hp0, hp0l, hp0n⟩ := hp
  have hp0le : p0 ≤ PA.sup id := Finset.le_sup (f := id) hp0
  obtain ⟨hp1, hp2, hp3⟩ := nxt_spec (S := PA) (c := ws.length) (by omega)
  have hpn : nxt PA ws.length < PA.sup id := by
    rcases hp3 p0 hp0 with h | h <;> omega
  -- the words without marks before the next split word
  obtain ⟨hlA2, hsA2⟩ := fill_run su (nxt PA ws.length - ws.length - 1) hlA hsA
    (by
      intro i hi1 hi2 hi
      rcases hp3 i hi with h | h <;> omega)
    (by omega)
  obtain ⟨hlB2, hsB2⟩ := fill_run su (nxt PA ws.length - ws.length - 1) hlB hsB
    (by
      intro i hi1 hi2 hi
      rcases hBord i hi with h | h | h
      · omega
      · omega
      · have := h _ hp1 hpn
        omega)
    (by omega)
  have hlen2 : (ws ++ fillWords ν j (nxt PA ws.length - ws.length - 1)).length + 1 =
      nxt PA ws.length := by
    simp only [List.length_append, fillWords_length]
    omega
  have hjc := le_fillEnd ν j (nxt PA ws.length - ws.length - 1)
  generalize fillEnd ν j (nxt PA ws.length - ws.length - 1) = c at hlA2 hlB2 hjc
  generalize hA2 : hA ++ fillMoves ν j (nxt PA ws.length - ws.length - 1) = hA2' at hlA2 hsA2
  generalize hB2 : hB ++ fillMoves ν j (nxt PA ws.length - ws.length - 1) = hB2' at hlB2 hsB2
  generalize hws2 : ws ++ fillWords ν j (nxt PA ws.length - ws.length - 1) = ws2 at hsA2 hsB2 hlen2
  have hposc := su.pos c
  by_cases hpB : nxt PA ws.length ∈ PB
  · -- a split word of both games
    set a := σ hA2' with ha
    set b' := σ hB2' with hb'
    have hIA : ∀ i ∈ (Finset.Ico c (c + a + 1) ∪ {c + a + b' + 1} : Finset ℕ),
        c ≤ i ∧ i < c + a + b' + 2 := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · have := Finset.mem_Ico.mp hi
        omega
      · have := Finset.mem_singleton.mp hi
        omega
    have hIB : ∀ i ∈ (Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} : Finset ℕ),
        c ≤ i ∧ i < c + a + b' + 2 := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · have := Finset.mem_Ico.mp hi
        omega
      · have := Finset.mem_singleton.mp hi
        omega
    have hcA : (Finset.Ico c (c + a + 1) ∪ {c + a + b' + 1} : Finset ℕ).card = a + 2 := by
      rw [Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Nat.card_Ico]
      omega
    have hcB : (Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} : Finset ℕ).card =
        b' + 2 := by
      rw [Finset.card_union_of_disjoint (by simp), Finset.card_singleton, Nat.card_Ico]
      omega
    obtain ⟨hlA3, hsA3⟩ := step_gHdr su hlA2 hsA2 ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact
      hpn⟩
      (a := a) rfl _ hcA hIA (j' := c + a + b' + 2) (by omega)
    obtain ⟨hlB3, hsB3⟩ := step_gHdr su hlB2 hsB2
      ⟨by rw [hlen2]; exact hpB, by rw [hlen2, ← hsup]; exact hpn⟩
      (a := b') rfl _ hcB hIB (j' := c + a + b' + 2) (by omega)
    have hsupA : ((Finset.Ico c (c + a + 1) ∪ {c + a + b' + 1} : Finset ℕ).image ν).sup id =
        ν (c + a + b' + 1) :=
      sup_image_top su.mono _ _ (fun i hi => by have := Finset.mem_Ico.mp hi; omega)
    have hsupB : ((Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} : Finset ℕ).image ν).sup
        id = ν (c + a + b' + 1) :=
      sup_image_top su.mono _ _ (fun i hi => by have := Finset.mem_Ico.mp hi; omega)
    have hlt : ν c < ν (c + a + b' + 1) := su.mono (by omega)
    have hcA_mem : ν c ∈ (Finset.Ico c (c + a + 1) ∪ {c + a + b' + 1} : Finset ℕ).image ν :=
      Finset.mem_image.mpr ⟨c, Finset.mem_union.mpr (Or.inl (Finset.mem_Ico.mpr ⟨le_rfl, by
        omega⟩)),
        rfl⟩
    obtain ⟨hlA4, hsA4⟩ := run_to_mark su hlA3 hsA3 (ν c) hcA_mem (by simpa using hposc)
      (by rw [hsupA]; exact hlt)
      (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact Or.inr (su.mono.monotone (hIA i hi).1))
    obtain ⟨hlB4, hsB4⟩ := play_digits su hlB3 hsB3 (ν c) (by simpa using hposc)
      (by rw [hsupB]; exact hlt)
      (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact Or.inr (su.mono.monotone (hIB i hi).1))
    simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hlA4 hsA4 hlB4 hsB4
    have hall : ∀ p' ∈ PA, p' ≤ ws2.length + 1 ∨ p' = PA.sup id := by
      intro p' hp'
      rcases hBord _ hpB with h | h | h
      · omega
      · omega
      · by_cases hp'n : p' = PA.sup id
        · exact Or.inr hp'n
        · left
          have hle : p' ≤ PA.sup id := Finset.le_sup (f := id) hp'
          have := h p' hp' (by omega)
          omega
    refine ⟨ws2, (Finset.Ico c (c + a + 1) ∪ {c + a + b' + 1} : Finset ℕ).image ν,
      (Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} : Finset ℕ).image ν,
      dg ν (c + a + b' + 2) (ν c), _, _, _, hlA4, hlB4, ?_, hlen2, ?_, hsA4, ?_, ?_, ?_,
      by omega⟩
    · refine ⟨hsup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro QA QB ⟨rfl, rfl⟩
        refine ⟨by rw [hsupA, hsupB], ?_, by rw [hlen2]; exact hpn⟩
        simp only [dg_length]
        rw [hsupA]
        exact hlt
      · intro h; cases h
      · intro y hy
        rcases hBord y hy with h | h | h
        · left
          simp only [TV.w0]
          omega
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro QA QB ⟨rfl, rfl⟩ y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        right
        rcases Finset.mem_union.mp hi with hi | hi
        · right
          intro a' ha' ha'lt
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
          rw [hsupA] at ha'lt
          have h1 := su.mono.lt_iff_lt.mp ha'lt
          have h2 := Finset.mem_Ico.mp hi
          rcases Finset.mem_union.mp hi' with hi' | hi'
          · have := Finset.mem_Ico.mp hi'
            exact su.mono.monotone (by omega)
          · have := Finset.mem_singleton.mp hi'
            omega
        · left
          rw [hsupB, Finset.mem_singleton.mp hi]
      · rintro QA QB ⟨rfl, rfl⟩ -
        exact hall
      · change ws2.length < PA.sup id
        omega
    · intro QA' QB' he
      cases he
      refine ⟨show ws2.length + 1 ∈ PA by rw [hlen2]; exact hp1, ?_,
        fun h => absurd (show ws2.length + 1 ∈ PB by rw [hlen2]; exact hpB) h⟩
      intro _ x hx hxlt hxmax
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [hsupA] at hxlt hxmax
      have hi1 := su.mono.lt_iff_lt.mp hxlt
      have hca : ν (c + a) ≤ ν i := hxmax _ (Finset.mem_image.mpr ⟨c + a, Finset.mem_union.mpr
        (Or.inl (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)), rfl⟩) (su.mono (by omega))
      have hi2 := su.mono.le_iff_le.mp hca
      have hi3 : i = c + a := by
        rcases Finset.mem_union.mp hi with hi | hi
        · have := Finset.mem_Ico.mp hi
          omega
        · have := Finset.mem_singleton.mp hi
          omega
      rw [hi3]
      exact Finset.mem_image.mpr ⟨c + a, Finset.mem_union.mpr
        (Or.inl (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)), rfl⟩
    · by_cases hmem : ν c ∈ (Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} :
          Finset ℕ).image ν
      · left
        rw [ite_eq_left hmem] at hsB4
        refine ⟨?_, hsB4⟩
        rw [TS.exh_mk', hsupA]
        refine ⟨hall, ?_⟩
        intro y hy
        obtain ⟨i0, hi0, hi0e⟩ := Finset.mem_image.mp hmem
        have hi0c : i0 = c := su.mono.injective hi0e
        have ha0 : a = 0 := by
          rw [hi0c] at hi0
          rcases Finset.mem_union.mp hi0 with hi0 | hi0
          · have := Finset.mem_Ico.mp hi0
            omega
          · have := Finset.mem_singleton.mp hi0
            omega
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        simp only [dg_length]
        rcases Finset.mem_union.mp hi with hi | hi
        · have := Finset.mem_Ico.mp hi
          left
          exact su.mono.monotone (by omega)
        · right
          rw [Finset.mem_singleton.mp hi]
      · right
        rw [ite_eq_right hmem] at hsB4
        exact hsB4
    · intro h
      exact absurd hpB h
    · intro hex _
      rw [TS.exh_mk', hsupA] at hex
      have ha0 : a = 0 := by
        rcases hex.2 (ν (c + a)) (Finset.mem_image.mpr ⟨c + a, Finset.mem_union.mpr
          (Or.inl (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)), rfl⟩) with h | h
        · simp only [dg_length] at h
          have := su.mono.le_iff_le.mp h
          omega
        · have := su.mono.injective h
          omega
      have hmem : ν c ∈ (Finset.Ico (c + a) (c + a + b' + 1) ∪ {c + a + b' + 1} :
          Finset ℕ).image ν :=
        Finset.mem_image.mpr ⟨c, Finset.mem_union.mpr
          (Or.inl (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)), rfl⟩
      rw [ite_eq_left hmem] at hsB4
      exact hsB4
  · -- a split word of the first game only
    set a := σ hA2' with ha
    have hcA : (Finset.Ico c (c + a + 2)).card = a + 2 := by
      rw [Nat.card_Ico]; omega
    obtain ⟨hlA3, hsA3⟩ := step_gHdr su hlA2 hsA2 ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact
      hpn⟩
      (a := a) rfl _ hcA (fun i hi => by have := Finset.mem_Ico.mp hi; omega)
      (j' := c + a + 2) (by omega)
    obtain ⟨hlB3, hsB3⟩ := step_plainHdr' su hlB2 (show c ≤ c + a + 1 by omega) hsB2
      (by rw [hlen2]; exact fun h => hpB h.1)
    have hsupA : ((Finset.Ico c (c + a + 2)).image ν).sup id = ν (c + a + 1) :=
      sup_image_Ico su.mono c (a + 1)
    have hlt : ν c < ν (c + a + 1) := su.mono (by omega)
    obtain ⟨hlA4, hsA4⟩ := run_to_mark su hlA3 hsA3 (ν c)
      (Finset.mem_image.mpr ⟨c, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩)
      (by simpa using hposc) (by rw [hsupA]; exact hlt)
      (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact Or.inr (su.mono.monotone (Finset.mem_Ico.mp hi).1))
    obtain ⟨hlB4, hsB4⟩ := run_digits su hlB3 hsB3 (ν c) (by simpa using hlt)
      (by
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        right
        simpa using hlt)
    simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hlA4 hsA4 hlB4 hsB4
    have hstage : c + a + 1 + 1 + ν c = c + a + 2 + ν c := by omega
    rw [hstage] at hlB4
    have hdigs : digs ν (c + a + 1 + 1) (ν c) = digs ν (c + a + 2) (ν c) := by
      rw [show c + a + 1 + 1 = c + a + 2 from by omega]
    have hdg : dg ν (c + a + 1 + 1) (ν c) = dg ν (c + a + 2) (ν c) := by
      rw [show c + a + 1 + 1 = c + a + 2 from by omega]
    rw [hdigs] at hlB4 hsB4
    rw [hdg] at hsB4
    refine ⟨ws2, (Finset.Ico c (c + a + 2)).image ν, {ν (c + a + 1)},
      dg ν (c + a + 2) (ν c), _, _, _, hlA4, hlB4, ?_, hlen2, ?_, hsA4, Or.inr hsB4, ?_, ?_,
      by omega⟩
    rotate_left
    · intro QA' QB' he
      cases he
      refine ⟨show ws2.length + 1 ∈ PA by rw [hlen2]; exact hp1, fun h => absurd (by
        have h' : ws2.length + 1 ∈ PB := h
        rw [hlen2] at h'
        exact h') hpB, ?_⟩
      intro _ y hy
      rw [Finset.mem_singleton.mp hy]
      simp
    · intro _
      refine ⟨?_, hsB4⟩
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      simp
    · intro hex hmrg
      rw [TS.exh_mk'] at hex
      refine absurd (hmrg _ hp1 hpn ?_) hpB
      intro p' hp' hp'lt
      rcases hex.1 p' hp' with h | h
      · omega
      · omega
    refine ⟨hsup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro QA QB ⟨rfl, rfl⟩
      refine ⟨by rw [hsupA]; simp, ?_, by rw [hlen2]; exact hpn⟩
      simp only [dg_length]
      rw [hsupA]
      exact hlt
    · intro h; cases h
    · intro y hy
      rcases hBord y hy with h | h | h
      · left
        simp only [TV.w0]
        omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro QA QB ⟨rfl, rfl⟩ y hy
      right; left
      rw [Finset.mem_singleton.mp hy]
      simp
    · rintro QA QB ⟨rfl, rfl⟩ ⟨y, hy, -, hy2⟩
      rw [Finset.mem_singleton.mp hy] at hy2
      simp at hy2
    · change ws2.length < PA.sup id
      omega

/-- The progress measure of a tree for the first game: the number of split words not yet
started, then the number of pending marks of the current word. -/
def TV.mu (v : TV) : ℕ ×ₗ ℕ :=
  toLex ((v.PA.filter (fun p => v.w0 < p ∧ p < v.PA.sup id)).card,
    ((v.hd.map Prod.fst).getD ∅ |>.filter (fun a => v.cur.length < a ∧
      a < ((v.hd.map Prod.fst).getD ∅).sup id)).card)

theorem card_filter_lt {S : Finset ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ S, P x → Q x) {x : ℕ} (hx : x ∈ S) (hQ : Q x) (hP : ¬ P x) :
    (S.filter P).card < (S.filter Q).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hQ⟩, fun hm => hP (Finset.mem_filter.mp hm).2⟩
  · intro y hy
    have := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨this.1, h y this.1 this.2⟩

/-- The tree runs to its next mark of the first game. -/
theorem adv (bs : BSetup adj σ ν) (v : TV) (hreg : v.Reg) (hne : ¬ v.A.exh)
    {j : ℕ} {hA hB : Hist} (hlA : BL adj σ ν j hA) (hlB : BL adj σ ν j hB)
    {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj hA = St.q io v.A oA tA) (hsB : stOf adj hB = St.q io v.B oB tB) :
    ∃ (v' : TV) (j' : ℕ) (hA' hB' : Hist), BL adj σ ν j' hA' ∧ BL adj σ ν j' hB' ∧ v'.Reg ∧
      v'.PA = v.PA ∧ v'.PB = v.PB ∧ v'.hd ≠ none ∧ v'.mu < v.mu ∧
      stOf adj hA' = (St.q io v'.A oA tA).afterMark ∧
      ((v'.A.exh ∧ stOf adj hB' = (St.q io v'.B oB tB).afterMark) ∨
        stOf adj hB' = St.q io v'.B oB tB) ∧
      (∀ p ∈ v.PA, v.w0 < p → p < v.PA.sup id → v'.w0 ≤ p) ∧
      (v.NoB → v'.NoB ∧ stOf adj hB' = St.q io v'.B oB tB) ∧
      (v.Junc → v'.Junc ∧ (v'.A.exh → Mrg v.PA v.PB →
        stOf adj hB' = (St.q io v'.B oB tB).afterMark)) ∧ j ≤ j' ∧
      (v.B.exh → v'.B.exh) ∧ (v.NoB → v'.B.exh → v.B.exh) ∧
      ((∃ QA QB, v.hd = some (QA, QB) ∧ ∃ x ∈ QA, v.cur.length < x ∧ x < QA.sup id) →
        v'.w0 = v.w0) := by
  classical
  have su := bs.su
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none =>
    have hcur : cur = [] := hreg.start rfl
    subst hcur
    have hne' : ∃ p ∈ PA, ws.length < p ∧ p ≠ PA.sup id := by
      by_contra hcon
      apply hne
      change TS.exh ⟨some PA, ws, none, []⟩
      rw [TS.exh_mk_none']
      intro p hp
      by_contra h
      push Not at h
      exact hcon ⟨p, hp, by omega, h.2⟩
    have hBord : ∀ y ∈ PB, y ≤ ws.length ∨ y = PB.sup id ∨ ∀ p ∈ PA, p < PA.sup id → p ≤ y := by
      intro y hy
      have := hreg.root_ord y hy
      simpa [TV.w0] using this
    obtain ⟨ws', QA, QB, cur', j', hA', hB', h1, h2, h3, h4, hJ, h5, h6, h7, h8, h9⟩ :=
      adv_new bs (PA := PA) (PB := PB) hreg.n_eq hne' hBord hlA hlB hsA hsB
    obtain ⟨p0, hp0, hp0l, hp0n⟩ := hne'
    have hp0le : p0 ≤ PA.sup id := Finset.le_sup (f := id) hp0
    obtain ⟨hn1, hn2, hn3⟩ := nxt_spec (S := PA) (c := ws.length) (by omega)
    have hpn : nxt PA ws.length < PA.sup id := by
      rcases hn3 p0 hp0 with h | h <;> omega
    refine ⟨⟨PA, PB, ws', some (QA, QB), cur'⟩, j', hA', hB', h1, h2, h3, rfl, rfl, by simp, ?_,
      h5, h6, ?_, ?_, fun _ => ⟨hJ, h8⟩, h9, ?_, ?_, ?_⟩
    rotate_right 3
    · intro hb
      have hb' : TS.exh ⟨some PB, ws, none, []⟩ := hb
      rw [TS.exh_mk_none'] at hb'
      have hnotB : nxt PA ws.length ∉ PB := by
        intro hmem
        have hneq0 : PA.sup id = PB.sup id := hreg.n_eq
        rcases hb' _ hmem with h | h
        · omega
        · rw [← hneq0] at h
          omega
      obtain ⟨hall, -⟩ := h7 hnotB
      change TS.exh ⟨some PB, ws', some QB, cur'⟩
      rw [TS.exh_mk']
      refine ⟨fun p hp => ?_, fun q hq => Or.inr (hall q hq)⟩
      rcases hb' p hp with h | h
      · left; omega
      · exact Or.inr h
    · intro hnb hb'
      have hb2 : TS.exh ⟨some PB, ws', some QB, cur'⟩ := hb'
      rw [TS.exh_mk'] at hb2
      change TS.exh ⟨some PB, ws, none, []⟩
      rw [TS.exh_mk_none']
      intro p hp
      have hnotB : nxt PA ws.length ∉ PB :=
        hnb.2 _ hn1 (show ws.length + 0 < _ by omega) hpn
      rcases hBord p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have h1 := h _ hn1 hpn
        rcases hb2.1 p hp with h2 | h2
        · have hpe : p = nxt PA ws.length := by omega
          rw [hpe] at hp
          exact absurd hp hnotB
        · exact Or.inr h2
    · rintro ⟨QA', QB', he, -⟩
      cases he
    · apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change (PA.filter (fun p => ws'.length + 1 < p ∧ p < PA.sup id)).card <
        (PA.filter (fun p => ws.length + 0 < p ∧ p < PA.sup id)).card
      exact card_filter_lt (fun x _ hx => ⟨by omega, hx.2⟩) hn1 ⟨by omega, hpn⟩ (by omega)
    · intro p hp hwp _
      change ws'.length + 1 ≤ p
      have hwp' : ws.length + 0 < p := hwp
      rcases hn3 p hp with h | h <;> omega
    · intro hnb
      have hnotB : nxt PA ws.length ∉ PB :=
        hnb.2 _ hn1 (show ws.length + 0 < _ by omega) hpn
      obtain ⟨hall, hsB⟩ := h7 hnotB
      refine ⟨⟨?_, ?_⟩, hsB⟩
      · intro QA' QB' he y hy _ hylt
        cases he
        rw [hall y hy] at hylt
        exact absurd hylt (lt_irrefl _)
      · intro p hp hwp hps
        have hwp' : ws'.length + 1 < p := hwp
        exact hnb.2 p hp (show ws.length + 0 < p by omega) hps
  | some QQ =>
    obtain ⟨QA, QB⟩ := QQ
    obtain ⟨hm, hcm, hwn⟩ : QA.sup id = QB.sup id ∧ cur.length < QA.sup id ∧
        ws.length + 1 < PA.sup id := hreg.inword QA QB rfl
    have hHord : ∀ y ∈ QB, y ≤ cur.length ∨ y = QB.sup id ∨
        ∀ a ∈ QA, a < QA.sup id → a ≤ y := hreg.hdr_ord QA QB rfl
    have hLast : (∃ y ∈ QB, cur.length < y ∧ y < QB.sup id) →
        ∀ p ∈ PA, p ≤ ws.length + 1 ∨ p = PA.sup id := hreg.last QA QB rfl
    have hRord : ∀ y ∈ PB, y ≤ ws.length + 1 ∨ y = PB.sup id ∨
        ∀ p ∈ PA, p < PA.sup id → p ≤ y := by
      intro y hy
      simpa [TV.w0] using hreg.root_ord y hy
    have hneq : PA.sup id = PB.sup id := hreg.n_eq
    have hsA' : stOf adj hA = St.q io ⟨some PA, ws, some QA, cur⟩ oA tA := hsA
    have hsB' : stOf adj hB = St.q io ⟨some PB, ws, some QB, cur⟩ oB tB := hsB
    obtain ⟨hn1, hn2, hn3⟩ := nxt_spec hcm
    by_cases h1 : nxt QA cur.length < QA.sup id
    · -- a pending mark of the first game in the current word
      obtain ⟨hlA1, hsA1⟩ := run_to_mark su hlA hsA' (nxt QA cur.length) hn1 hn2 h1 hn3
      obtain ⟨hlB1, hsB1⟩ := play_digits su hlB hsB' (nxt QA cur.length) hn2
        (by rw [← hm]; exact h1)
        (by
          intro y hy
          rcases hHord y hy with h | h | h
          · exact Or.inl h
          · right; rw [h, ← hm]; exact h1.le
          · exact Or.inr (h _ hn1 h1))
      have hadd : cur.length + (nxt QA cur.length - cur.length) = nxt QA cur.length := by omega
      refine ⟨⟨PA, PB, ws, some (QA, QB), cur ++ dg ν j (nxt QA cur.length - cur.length)⟩, _, _, _,
        hlA1, hlB1, ?_, rfl, rfl, by simp, ?_, hsA1, ?_, ?_, ?_, ?_, by omega, ?_, ?_, fun _ => rfl⟩
      rotate_right 2
      · intro hb
        have hb' : TS.exh ⟨some PB, ws, some QB, cur⟩ := hb
        rw [TS.exh_mk'] at hb'
        change TS.exh ⟨some PB, ws, some QB, cur ++ dg ν j (nxt QA cur.length - cur.length)⟩
        rw [TS.exh_mk', List.length_append, dg_length, hadd]
        refine ⟨hb'.1, fun q hq => ?_⟩
        rcases hb'.2 q hq with h | h
        · left; omega
        · exact Or.inr h
      · intro hnb hb'
        have hb2 : TS.exh ⟨some PB, ws, some QB,
            cur ++ dg ν j (nxt QA cur.length - cur.length)⟩ := hb'
        rw [TS.exh_mk', List.length_append, dg_length, hadd] at hb2
        change TS.exh ⟨some PB, ws, some QB, cur⟩
        rw [TS.exh_mk']
        refine ⟨hb2.1, fun q hq => ?_⟩
        have hxB : nxt QA cur.length ∉ QB := fun hx =>
          hnb.1 QA QB rfl _ hx hn2 (by rw [← hm]; exact h1) hn1
        rcases hb2.2 q hq with h | h
        · rcases hHord q hq with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · have h3 := h' _ hn1 h1
            have hqe : q = nxt QA cur.length := by omega
            rw [hqe] at hq
            exact absurd hq hxB
        · exact Or.inr h
      · refine ⟨hneq, ?_, ?_, ?_, ?_, ?_, hreg.lt⟩
        · intro QA' QB' he
          cases he
          refine ⟨hm, ?_, hwn⟩
          change (cur ++ dg ν j (nxt QA cur.length - cur.length)).length < QA.sup id
          rw [List.length_append, dg_length, hadd]
          exact h1
        · intro h; cases h
        · exact hreg.root_ord
        · intro QA' QB' he y hy
          cases he
          change y ≤ (cur ++ dg ν j (nxt QA cur.length - cur.length)).length ∨ _
          rw [List.length_append, dg_length, hadd]
          rcases hHord y hy with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · intro QA' QB' he hex
          cases he
          obtain ⟨y, hy, hy1, hy2⟩ := hex
          have hy1' : (cur ++ dg ν j (nxt QA cur.length - cur.length)).length < y := hy1
          rw [List.length_append, dg_length, hadd] at hy1'
          exact hLast ⟨y, hy, by omega, hy2⟩
      · apply Prod.Lex.toLex_lt_toLex.mpr
        right
        refine ⟨rfl, ?_⟩
        change (QA.filter (fun a => (cur ++ dg ν j (nxt QA cur.length - cur.length)).length < a ∧
            a < QA.sup id)).card <
          (QA.filter (fun a => cur.length < a ∧ a < QA.sup id)).card
        rw [List.length_append, dg_length, hadd]
        exact card_filter_lt (fun x _ hx => ⟨by omega, hx.2⟩) hn1 ⟨hn2, h1⟩ (by omega)
      · by_cases hqB : nxt QA cur.length ∈ QB
        · left
          rw [ite_eq_left hqB] at hsB1
          refine ⟨?_, hsB1⟩
          change TS.exh ⟨some PA, ws, some QA, cur ++ dg ν j (nxt QA cur.length - cur.length)⟩
          rw [TS.exh_mk', List.length_append, dg_length, hadd]
          refine ⟨hLast ⟨_, hqB, hn2, by rw [← hm]; exact h1⟩, ?_⟩
          intro y hy
          rcases hHord _ hqB with h | h | h
          · omega
          · rw [← hm] at h; omega
          · by_cases hym : y = QA.sup id
            · exact Or.inr hym
            · left
              have hle : y ≤ QA.sup id := Finset.le_sup (f := id) hy
              exact h y hy (by omega)
        · right
          rw [ite_eq_right hqB] at hsB1
          exact hsB1
      · intro p _ hwp _
        exact le_of_lt hwp
      · intro hnb
        have hxB : nxt QA cur.length ∉ QB := fun hx =>
          hnb.1 QA QB rfl _ hx hn2 (by rw [← hm]; exact h1) hn1
        rw [ite_eq_right hxB] at hsB1
        refine ⟨⟨?_, hnb.2⟩, hsB1⟩
        intro QA' QB' he y hy hcy hylt
        cases he
        have hcy' : (cur ++ dg ν j (nxt QA cur.length - cur.length)).length < y := hcy
        rw [List.length_append, dg_length, hadd] at hcy'
        exact hnb.1 QA QB rfl y hy (show cur.length < y by omega) hylt
      · intro hJ
        obtain ⟨hcA, hboth, hplain⟩ := hJ QA QB rfl
        refine ⟨?_, ?_⟩
        · intro QA' QB' he
          cases he
          exact ⟨hcA, hboth, hplain⟩
        · intro hex hmrg
          have hex' : TS.exh ⟨some PA, ws, some QA,
              cur ++ dg ν j (nxt QA cur.length - cur.length)⟩ := hex
          rw [TS.exh_mk', List.length_append, dg_length, hadd] at hex'
          have hwB : ws.length + 1 ∈ PB := hmrg _ hcA hwn (fun p' hp' hp'lt => by
            have hp'lt' : p' < PA.sup id := hp'lt
            change p' ≤ ws.length + 1
            rcases hex'.1 p' hp' with h | h <;> omega)
          have hxB : nxt QA cur.length ∈ QB := hboth hwB _ hn1 h1 (fun a ha halt => by
            rcases hex'.2 a ha with h | h <;> omega)
          rw [ite_eq_left hxB] at hsB1
          exact hsB1
    · -- the current word has no pending mark of the first game
      have hAno : ∀ y ∈ QA, y ≤ cur.length ∨ y = QA.sup id := by
        intro y hy
        have hle : y ≤ QA.sup id := Finset.le_sup (f := id) hy
        rcases hn3 y hy with h | h
        · exact Or.inl h
        · right; omega
      have hne' : ∃ p ∈ PA, ws.length + 1 < p ∧ p ≠ PA.sup id := by
        by_contra hcon
        apply hne
        change TS.exh ⟨some PA, ws, some QA, cur⟩
        rw [TS.exh_mk']
        refine ⟨?_, hAno⟩
        intro p hp
        by_contra h
        push Not at h
        exact hcon ⟨p, hp, by omega, h.2⟩
      have hBno : ∀ y ∈ QB, y ≤ cur.length ∨ y = QB.sup id := by
        intro y hy
        by_contra hcon
        push Not at hcon
        have hle : y ≤ QB.sup id := Finset.le_sup (f := id) hy
        have := hLast ⟨y, hy, by omega, by omega⟩
        obtain ⟨p, hp, hp1, hp2⟩ := hne'
        rcases this p hp with h | h <;> omega
      obtain ⟨hlA1, hsA1⟩ := run_to_end su hlA hsA' hcm hAno (by omega)
      obtain ⟨hlB1, hsB1⟩ := run_to_end su hlB hsB' (by rw [← hm]; exact hcm) hBno
        (by rw [← hneq]; omega)
      rw [← hm] at hlB1 hsB1
      have hlen1 : (ws ++ [cur ++ dg ν j (QA.sup id - cur.length)]).length = ws.length + 1 := by
        simp
      have hBord : ∀ y ∈ PB, y ≤ (ws ++ [cur ++ dg ν j (QA.sup id - cur.length)]).length ∨
          y = PB.sup id ∨ ∀ p ∈ PA, p < PA.sup id → p ≤ y := by
        intro y hy
        rw [hlen1]
        exact hRord y hy
      obtain ⟨ws', QA', QB', cur', j', hA', hB', g1, g2, g3, g4, gJ, g5, g6, g7, g8, g9⟩ :=
        adv_new bs (PA := PA) (PB := PB) hneq
          (ws := ws ++ [cur ++ dg ν j (QA.sup id - cur.length)])
          (by rw [hlen1]; exact hne') hBord hlA1 hlB1 hsA1 hsB1
      rw [hlen1] at g4 g7
      obtain ⟨p0, hp0, hp0l, hp0n⟩ := hne'
      have hp0le : p0 ≤ PA.sup id := Finset.le_sup (f := id) hp0
      obtain ⟨hq1, hq2, hq3⟩ := nxt_spec (S := PA) (c := ws.length + 1) (by omega)
      have hpn : nxt PA (ws.length + 1) < PA.sup id := by
        rcases hq3 p0 hp0 with h | h <;> omega
      refine ⟨⟨PA, PB, ws', some (QA', QB'), cur'⟩, j', hA', hB', g1, g2, g3, rfl, rfl, by simp,
        ?_, g5, g6, ?_, ?_, fun _ => ⟨gJ, g8⟩, by omega, ?_, ?_, ?_⟩
      rotate_right 3
      · intro hb
        have hb' : TS.exh ⟨some PB, ws, some QB, cur⟩ := hb
        rw [TS.exh_mk'] at hb'
        have hnotB : nxt PA (ws.length + 1) ∉ PB := by
          intro hmem
          rcases hb'.1 _ hmem with h | h
          · omega
          · rw [← hneq] at h
            omega
        obtain ⟨hall, -⟩ := g7 hnotB
        change TS.exh ⟨some PB, ws', some QB', cur'⟩
        rw [TS.exh_mk']
        refine ⟨fun p hp => ?_, fun q hq => Or.inr (hall q hq)⟩
        rcases hb'.1 p hp with h | h
        · left; omega
        · exact Or.inr h
      · intro hnb hb'
        have hb2 : TS.exh ⟨some PB, ws', some QB', cur'⟩ := hb'
        rw [TS.exh_mk'] at hb2
        change TS.exh ⟨some PB, ws, some QB, cur⟩
        rw [TS.exh_mk']
        refine ⟨fun p hp => ?_, hBno⟩
        have hnotB : nxt PA (ws.length + 1) ∉ PB :=
          hnb.2 _ hq1 (show ws.length + 1 < _ from hq2) hpn
        rcases hRord p hp with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · have h1 := h _ hq1 hpn
          rcases hb2.1 p hp with h2 | h2
          · have hpe : p = nxt PA (ws.length + 1) := by omega
            rw [hpe] at hp
            exact absurd hp hnotB
          · exact Or.inr h2
      · rintro ⟨QA'', QB'', he, x, hx, hx1, hx2⟩
        cases he
        exfalso
        apply h1
        have hx1' : cur.length < x := hx1
        have hx2' : x < QA.sup id := hx2
        rcases hn3 x hx with h | h <;> omega
      · apply Prod.Lex.toLex_lt_toLex.mpr
        left
        change (PA.filter (fun p => ws'.length + 1 < p ∧ p < PA.sup id)).card <
          (PA.filter (fun p => ws.length + 1 < p ∧ p < PA.sup id)).card
        exact card_filter_lt (fun x _ hx => ⟨by omega, hx.2⟩) hq1 ⟨hq2, hpn⟩ (by omega)
      · intro p hp hwp _
        change ws'.length + 1 ≤ p
        have hwp' : ws.length + 1 < p := hwp
        rcases hq3 p hp with h | h <;> omega
      · intro hnb
        have hnotB : nxt PA (ws.length + 1) ∉ PB :=
          hnb.2 _ hq1 (show ws.length + 1 < _ from hq2) hpn
        obtain ⟨hall, hsB⟩ := g7 hnotB
        refine ⟨⟨?_, ?_⟩, hsB⟩
        · intro QA'' QB'' he y hy _ hylt
          cases he
          rw [hall y hy] at hylt
          exact absurd hylt (lt_irrefl _)
        · intro p hp hwp hps
          have hwp' : ws'.length + 1 < p := hwp
          exact hnb.2 p hp (show ws.length + 1 < p by omega) hps

/-- The tree runs to its next mark of the first game (packaged form). -/
theorem advK (bs : BSetup adj σ ν) (v : TV) (hreg : v.Reg) (hne : ¬ v.A.exh)
    {j : ℕ} {hA hB : Hist} (hlA : BL adj σ ν j hA) (hlB : BL adj σ ν j hB)
    {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj hA = St.q io v.A oA tA) (hsB : stOf adj hB = St.q io v.B oB tB) :
    ∃ (v' : TV) (j' : ℕ) (hA' hB' : Hist), BL adj σ ν j' hA' ∧ BL adj σ ν j' hB' ∧ v'.Reg ∧
      v.Keep v' ∧ v'.hd ≠ none ∧ v'.mu < v.mu ∧
      stOf adj hA' = (St.q io v'.A oA tA).afterMark ∧
      ((v'.A.exh ∧ stOf adj hB' = (St.q io v'.B oB tB).afterMark) ∨
        stOf adj hB' = St.q io v'.B oB tB) ∧
      (∀ p ∈ v.PA, v.w0 < p → p < v.PA.sup id → v'.w0 ≤ p) ∧
      (v.NoB → stOf adj hB' = St.q io v'.B oB tB) ∧
      (v.Junc → v'.A.exh → Mrg v.PA v.PB →
        stOf adj hB' = (St.q io v'.B oB tB).afterMark) ∧ j ≤ j' ∧
      ((∃ QA QB, v.hd = some (QA, QB) ∧ ∃ x ∈ QA, v.cur.length < x ∧ x < QA.sup id) →
        v'.w0 = v.w0) := by
  obtain ⟨v', j', hA', hB', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c15,
    c16, c17⟩ := adv bs v hreg hne hlA hlB hsA hsB
  exact ⟨v', j', hA', hB', c1, c2, c3,
    ⟨c4, c5, fun h => (c11 h).1, fun h => (c12 h).1, c15, c16⟩, c6, c7, c8, c9, c10,
    fun h => (c11 h).2, fun h => (c12 h).2, c13, c17⟩

end Advance

end OrdinalPartition

end

section

namespace OrdinalPartition

theorem checkQ_in_F (a o : TS) : St.checkQ true false a o ↔ (a.exh ↔ o.exh) := by
  simp [St.checkQ, St.checkAt]

theorem checkQ_in_S (a o : TS) : St.checkQ true true a o ↔ ¬ o.exh := by
  simp [St.checkQ, St.checkAt]

theorem checkQ_out_F (a o : TS) : St.checkQ false false a o ↔ ¬ o.exh := by
  simp [St.checkQ, St.checkAt]

theorem checkQ_out_S (a o : TS) : St.checkQ false true a o ↔ (a.exh ↔ o.exh) := by
  simp [St.checkQ, St.checkAt]

section Loops

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- A mark made against a tree that already has its root chunk. -/
theorem mark_ok' (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} {t : Bool} (hs : stOf adj h = (St.q io a o t).afterMark) (hr : o.root ≠ none) :
    St.checkQ io t a o ∧ stOf adj h = St.q io o a (!t) := by
  obtain ⟨-, h2, h3⟩ := mark_ok bs hl hs
  rcases h2 with h2 | h2
  · exact absurd h2 hr
  · exact ⟨h2, h3⟩

/-- A mark made by the first tree of a game. -/
theorem mark_okF (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o false).afterMark) (hr : o.root ≠ none) :
    St.checkQ io false a o ∧ stOf adj h = St.q io o a true :=
  mark_ok' bs hl hs hr

/-- A mark made by the second tree of a game. -/
theorem mark_okS (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o true).afterMark) (hr : o.root ≠ none) :
    St.checkQ io true a o ∧ stOf adj h = St.q io o a false :=
  mark_ok' bs hl hs hr

/-- From the start of a word, a tree without further marks is completed in both games. -/
theorem fin2_start (bs : BSetup adj σ ν) {PA PB : Finset ℕ} {ws : List (List ℕ)}
    (hn : PA.sup id = PB.sup id) (hlt : ws.length < PA.sup id)
    (hPA : ∀ p ∈ PA, p ≤ ws.length ∨ p = PA.sup id)
    (hPB : ∀ p ∈ PB, p ≤ ws.length ∨ p = PB.sup id)
    {j : ℕ} {hA hB : Hist} (hlA : BL adj σ ν j hA) (hlB : BL adj σ ν j hB)
    {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj hA = St.q io ⟨some PA, ws, none, []⟩ oA tA)
    (hsB : stOf adj hB = St.q io ⟨some PB, ws, none, []⟩ oB tB) :
    ∃ (ws' : List (List ℕ)) (j' : ℕ) (hA' hB' : Hist), BL adj σ ν j' hA' ∧ BL adj σ ν j' hB' ∧
      ws'.length = PA.sup id ∧
      stOf adj hA' = (St.q io ⟨some PA, ws', none, []⟩ oA tA).afterComplete adj ∧
      stOf adj hB' = (St.q io ⟨some PB, ws', none, []⟩ oB tB).afterComplete adj ∧ j ≤ j' := by
  have su := bs.su
  obtain ⟨k, hk⟩ : ∃ k, ws.length + k + 1 = PA.sup id := ⟨PA.sup id - ws.length - 1, by omega⟩
  obtain ⟨hlA1, hsA1⟩ := fill_run su k hlA hsA
    (by
      intro i hi1 hi2 hi
      rcases hPA i hi with h | h <;> omega)
    (by omega)
  obtain ⟨hlB1, hsB1⟩ := fill_run su k hlB hsB
    (by
      intro i hi1 hi2 hi
      rcases hPB i hi with h | h <;> omega)
    (by omega)
  have hlen : (ws ++ fillWords ν j k).length + 1 = PA.sup id := by
    simp only [List.length_append, fillWords_length]
    omega
  obtain ⟨hlA2, hsA2⟩ := step_lastWord su hlA1 hsA1 hlen
  obtain ⟨hlB2, hsB2⟩ := step_lastWord su hlB1 hsB1 (by rw [← hn]; exact hlen)
  have hjc := le_fillEnd ν j k
  refine ⟨_, _, _, _, hlA2, hlB2, ?_, hsA2, hsB2, by omega⟩
  simp only [List.length_append, fillWords_length, List.length_cons, List.length_nil]
  omega

/-- A tree without further marks is completed in both games. -/
theorem fin2 (bs : BSetup adj σ ν) (v : TV) (hreg : v.Reg) (hAe : v.A.exh) (hBe : v.B.exh)
    {j : ℕ} {hA hB : Hist} (hlA : BL adj σ ν j hA) (hlB : BL adj σ ν j hB)
    {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj hA = St.q io v.A oA tA) (hsB : stOf adj hB = St.q io v.B oB tB) :
    ∃ (ws' : List (List ℕ)) (j' : ℕ) (hA' hB' : Hist), BL adj σ ν j' hA' ∧ BL adj σ ν j' hB' ∧
      ws'.length = v.PA.sup id ∧
      stOf adj hA' = (St.q io ⟨some v.PA, ws', none, []⟩ oA tA).afterComplete adj ∧
      stOf adj hB' = (St.q io ⟨some v.PB, ws', none, []⟩ oB tB).afterComplete adj ∧ j ≤ j' := by
  have su := bs.su
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none =>
    have hcur : cur = [] := hreg.start rfl
    subst hcur
    have hAe' : TS.exh ⟨some PA, ws, none, []⟩ := hAe
    have hBe' : TS.exh ⟨some PB, ws, none, []⟩ := hBe
    rw [TS.exh_mk_none'] at hAe' hBe'
    exact fin2_start bs hreg.n_eq hreg.lt hAe' hBe' hlA hlB hsA hsB
  | some QQ =>
    obtain ⟨QA, QB⟩ := QQ
    obtain ⟨hm, hcm, hwn⟩ : QA.sup id = QB.sup id ∧ cur.length < QA.sup id ∧
        ws.length + 1 < PA.sup id := hreg.inword QA QB rfl
    have hAe' : TS.exh ⟨some PA, ws, some QA, cur⟩ := hAe
    have hBe' : TS.exh ⟨some PB, ws, some QB, cur⟩ := hBe
    rw [TS.exh_mk'] at hAe' hBe'
    have hneq : PA.sup id = PB.sup id := hreg.n_eq
    have hsA' : stOf adj hA = St.q io ⟨some PA, ws, some QA, cur⟩ oA tA := hsA
    have hsB' : stOf adj hB = St.q io ⟨some PB, ws, some QB, cur⟩ oB tB := hsB
    obtain ⟨hlA1, hsA1⟩ := run_to_end su hlA hsA' hcm hAe'.2 (by omega)
    obtain ⟨hlB1, hsB1⟩ := run_to_end su hlB hsB' (by rw [← hm]; exact hcm) hBe'.2
      (by rw [← hneq]; omega)
    rw [← hm] at hlB1 hsB1
    have hlen1 : (ws ++ [cur ++ dg ν j (QA.sup id - cur.length)]).length = ws.length + 1 := by
      simp
    obtain ⟨ws', j', hA', hB', g1, g2, g3, g4, g5, g6⟩ :=
      fin2_start bs hneq (ws := ws ++ [cur ++ dg ν j (QA.sup id - cur.length)])
        (by rw [hlen1]; exact hwn)
        (by
          intro p hp
          rw [hlen1]
          exact hAe'.1 p hp)
        (by
          intro p hp
          rw [hlen1]
          exact hBe'.1 p hp)
        hlA1 hlB1 hsA1 hsB1
    exact ⟨ws', j', hA', hB', g1, g2, g3, g4, g5, by omega⟩

/-- An outside game between two trees is run until neither tree has further marks. -/
theorem loop_out (bs : BSetup adj σ ν) (m : ℕ ×ₗ ℕ) : ∀ (vF vS : TV), vF.mu = m → vF.Reg →
    vS.Reg → ¬ vF.A.exh → vF.NoB → ∀ {j : ℕ} {hG hF hS : Hist} {oF oS : TS} {tF tS : Bool},
    BL adj σ ν j hG → BL adj σ ν j hF → BL adj σ ν j hS →
    stOf adj hG = St.q false vF.A vS.A false → stOf adj hF = St.q false vF.B oF tF →
    stOf adj hS = St.q false vS.B oS tS →
    ∃ (vF' vS' : TV) (j' : ℕ) (hG' hF' hS' : Hist), BL adj σ ν j' hG' ∧ BL adj σ ν j' hF' ∧
      BL adj σ ν j' hS' ∧ vF'.Reg ∧ vS'.Reg ∧ vF.Keep vF' ∧ vS.Keep vS' ∧ vS'.hd ≠ none ∧
      vF'.A.exh ∧ vS'.A.exh ∧
      stOf adj hG' = St.q false vF'.A vS'.A false ∧ stOf adj hF' = St.q false vF'.B oF tF ∧
      (vS.NoB → stOf adj hS' = St.q false vS'.B oS tS) ∧
      (vS.Junc → Mrg vS.PA vS.PB → stOf adj hS' = (St.q false vS'.B oS tS).afterMark) ∧
      j ≤ j' := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  intro vF vS hm regF regS hneF nobF j hG hF hS oF oS tF tS hlG hlF hlS hsG hsF hsS
  have su := bs.su
  obtain ⟨vF1, j1, hG1, hF1, hlG1, hlF1, regF1, kF1, -, hmu1, hsG1, -, -, hnob1, -, hj1, -⟩ :=
    advK bs vF regF hneF hlG hlF hsG hsF
  have hsF1 := hnob1 nobF
  obtain ⟨hchk1, hsG1'⟩ := mark_okF bs hlG1 hsG1 (Option.some_ne_none _)
  rw [checkQ_out_F] at hchk1
  obtain ⟨vS1, j2, hG2, hS2, hlG2, hlS2, regS1, kS1, hdS1, -, hsG2, hdis, -, hnobS, hjuncS,
    hj2, -⟩ := advK bs vS regS hchk1 hlG1 (hlS.mono' su hj1) hsG1' hsS
  obtain ⟨hchk2, hsG2'⟩ := mark_okS bs hlG2 hsG2 (Option.some_ne_none _)
  rw [checkQ_out_S] at hchk2
  by_cases hex : vF1.A.exh
  · refine ⟨vF1, vS1, j2, hG2, hF1, hS2, hlG2, hlF1.mono' su hj2, hlS2, regF1, regS1, kF1, kS1,
      hdS1, hex, hchk2.mpr hex, hsG2', hsF1, hnobS, ?_, by omega⟩
    intro hJ hM
    exact hjuncS hJ (hchk2.mpr hex) hM
  · have hexS : ¬ vS1.A.exh := fun h => hex (hchk2.mp h)
    have hsS2 : stOf adj hS2 = St.q false vS1.B oS tS := by
      rcases hdis with ⟨h, -⟩ | h
      · exact absurd h hexS
      · exact h
    obtain ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
      k14, k15⟩ := ih vF1.mu (by rw [← hm]; exact hmu1) vF1 vS1 rfl regF1 regS1 hex
        (kF1.nob nobF) hlG2 (hlF1.mono' su hj2) hlS2 hsG2' hsF1 hsS2
    refine ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, kF1.trans k6, kS1.trans k7, k8, k9,
      k10, k11, k12, ?_, ?_, by omega⟩
    · intro hn
      exact k13 (kS1.nob hn)
    · intro hJ hM
      exact k14 (kS1.junc hJ) (by rw [kS1.pa, kS1.pb]; exact hM)

/-- An outside game, starting with a mark of the second tree. -/
theorem loop_outS (bs : BSetup adj σ ν) (vF vS : TV) (regF : vF.Reg) (regS : vS.Reg)
    (hneS : ¬ vS.A.exh) (nobF : vF.NoB) {j : ℕ} {hG hF hS : Hist} {oF oS : TS} {tF tS : Bool}
    (hlG : BL adj σ ν j hG) (hlF : BL adj σ ν j hF) (hlS : BL adj σ ν j hS)
    (hsG : stOf adj hG = St.q false vS.A vF.A true) (hsF : stOf adj hF = St.q false vF.B oF tF)
    (hsS : stOf adj hS = St.q false vS.B oS tS) :
    ∃ (vF' vS' : TV) (j' : ℕ) (hG' hF' hS' : Hist), BL adj σ ν j' hG' ∧ BL adj σ ν j' hF' ∧
      BL adj σ ν j' hS' ∧ vF'.Reg ∧ vS'.Reg ∧ vF.Keep vF' ∧ vS.Keep vS' ∧ vS'.hd ≠ none ∧
      vF'.A.exh ∧ vS'.A.exh ∧
      stOf adj hG' = St.q false vF'.A vS'.A false ∧ stOf adj hF' = St.q false vF'.B oF tF ∧
      (vS.NoB → stOf adj hS' = St.q false vS'.B oS tS) ∧
      (vS.Junc → Mrg vS.PA vS.PB → stOf adj hS' = (St.q false vS'.B oS tS).afterMark) ∧
      j ≤ j' := by
  have su := bs.su
  obtain ⟨vS1, j2, hG2, hS2, hlG2, hlS2, regS1, kS1, hdS1, -, hsG2, hdis, -, hnobS, hjuncS,
    hj2, -⟩ := advK bs vS regS hneS hlG hlS hsG hsS
  obtain ⟨hchk2, hsG2'⟩ := mark_okS bs hlG2 hsG2 (Option.some_ne_none _)
  rw [checkQ_out_S] at hchk2
  by_cases hex : vF.A.exh
  · refine ⟨vF, vS1, j2, hG2, hF, hS2, hlG2, hlF.mono' su hj2, hlS2, regF, regS1, TV.Keep.refl _,
      kS1, hdS1, hex, hchk2.mpr hex, hsG2', hsF, hnobS, ?_, hj2⟩
    intro hJ hM
    exact hjuncS hJ (hchk2.mpr hex) hM
  · have hexS : ¬ vS1.A.exh := fun h => hex (hchk2.mp h)
    have hsS2 : stOf adj hS2 = St.q false vS1.B oS tS := by
      rcases hdis with ⟨h, -⟩ | h
      · exact absurd h hexS
      · exact h
    obtain ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
      k14, k15⟩ := loop_out bs vF.mu vF vS1 rfl regF regS1 hex nobF hlG2 (hlF.mono' su hj2)
        hlS2 hsG2' hsF hsS2
    refine ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, kS1.trans k7, k8, k9,
      k10, k11, k12, ?_, ?_, by omega⟩
    · intro hn
      exact k13 (kS1.nob hn)
    · intro hJ hM
      exact k14 (kS1.junc hJ) (by rw [kS1.pa, kS1.pb]; exact hM)

/-- An inside game between two trees is run until neither tree has further marks. -/
theorem loop_in (bs : BSetup adj σ ν) (m : ℕ ×ₗ ℕ) : ∀ (vF vS : TV), vF.mu = m → vF.Reg →
    vS.Reg → ¬ vF.A.exh → vS.NoB → ∀ {j : ℕ} {hG hF hS : Hist} {oF oS : TS} {tF tS : Bool},
    BL adj σ ν j hG → BL adj σ ν j hF → BL adj σ ν j hS →
    stOf adj hG = St.q true vF.A vS.A false → stOf adj hF = St.q true vF.B oF tF →
    stOf adj hS = St.q true vS.B oS tS →
    ∃ (vF' vS' : TV) (j' : ℕ) (hG' hF' hS' : Hist), BL adj σ ν j' hG' ∧ BL adj σ ν j' hF' ∧
      BL adj σ ν j' hS' ∧ vF'.Reg ∧ vS'.Reg ∧ vF.Keep vF' ∧ vS.Keep vS' ∧ vF'.hd ≠ none ∧
      vF'.A.exh ∧ vS'.A.exh ∧
      stOf adj hG' = St.q true vS'.A vF'.A true ∧ stOf adj hS' = St.q true vS'.B oS tS ∧
      (vF.NoB → stOf adj hF' = St.q true vF'.B oF tF) ∧
      (vF.Junc → Mrg vF.PA vF.PB → stOf adj hF' = (St.q true vF'.B oF tF).afterMark) ∧
      j ≤ j' := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  intro vF vS hm regF regS hneF nobS j hG hF hS oF oS tF tS hlG hlF hlS hsG hsF hsS
  have su := bs.su
  obtain ⟨vF1, j1, hG1, hF1, hlG1, hlF1, regF1, kF1, hdF1, hmu1, hsG1, hdis, -, hnobF,
    hjuncF, hj1, -⟩ := advK bs vF regF hneF hlG hlF hsG hsF
  obtain ⟨hchk1, hsG1'⟩ := mark_okF bs hlG1 hsG1 (Option.some_ne_none _)
  rw [checkQ_in_F] at hchk1
  by_cases hex : vF1.A.exh
  · refine ⟨vF1, vS, j1, hG1, hF1, hS, hlG1, hlF1, hlS.mono' su hj1, regF1, regS, kF1,
      TV.Keep.refl _, hdF1, hex, hchk1.mp hex, hsG1', hsS, hnobF, ?_, hj1⟩
    intro hJ hM
    exact hjuncF hJ hex hM
  · have hexS : ¬ vS.A.exh := fun h => hex (hchk1.mpr h)
    have hsF1 : stOf adj hF1 = St.q true vF1.B oF tF := by
      rcases hdis with ⟨h, -⟩ | h
      · exact absurd h hex
      · exact h
    obtain ⟨vS1, j2, hG2, hS2, hlG2, hlS2, regS1, kS1, -, -, hsG2, -, -, hnobS, -, hj2, -⟩ :=
      advK bs vS regS hexS hlG1 (hlS.mono' su hj1) hsG1' hsS
    have hsS2 := hnobS nobS
    obtain ⟨-, hsG2'⟩ := mark_okS bs hlG2 hsG2 (Option.some_ne_none _)
    obtain ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
      k14, k15⟩ := ih vF1.mu (by rw [← hm]; exact hmu1) vF1 vS1 rfl regF1 regS1 hex
        (kS1.nob nobS) hlG2 (hlF1.mono' su hj2) hlS2 hsG2' hsF1 hsS2
    refine ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, kF1.trans k6, kS1.trans k7, k8, k9,
      k10, k11, k12, ?_, ?_, by omega⟩
    · intro hn
      exact k13 (kF1.nob hn)
    · intro hJ hM
      exact k14 (kF1.junc hJ) (by rw [kF1.pa, kF1.pb]; exact hM)

/-- An inside game, starting with a mark of the second tree. -/
theorem loop_inS (bs : BSetup adj σ ν) (vF vS : TV) (regF : vF.Reg) (regS : vS.Reg)
    (hneS : ¬ vS.A.exh) (nobS : vS.NoB) {j : ℕ} {hG hF hS : Hist} {oF oS : TS} {tF tS : Bool}
    (hlG : BL adj σ ν j hG) (hlF : BL adj σ ν j hF) (hlS : BL adj σ ν j hS)
    (hsG : stOf adj hG = St.q true vS.A vF.A true) (hsF : stOf adj hF = St.q true vF.B oF tF)
    (hsS : stOf adj hS = St.q true vS.B oS tS) :
    ∃ (vF' vS' : TV) (j' : ℕ) (hG' hF' hS' : Hist), BL adj σ ν j' hG' ∧ BL adj σ ν j' hF' ∧
      BL adj σ ν j' hS' ∧ vF'.Reg ∧ vS'.Reg ∧ vF.Keep vF' ∧ vS.Keep vS' ∧ vF'.hd ≠ none ∧
      vF'.A.exh ∧ vS'.A.exh ∧
      stOf adj hG' = St.q true vS'.A vF'.A true ∧ stOf adj hS' = St.q true vS'.B oS tS ∧
      (vF.NoB → stOf adj hF' = St.q true vF'.B oF tF) ∧
      (vF.Junc → Mrg vF.PA vF.PB → stOf adj hF' = (St.q true vF'.B oF tF).afterMark) ∧
      j ≤ j' := by
  have su := bs.su
  obtain ⟨vS1, j2, hG2, hS2, hlG2, hlS2, regS1, kS1, -, -, hsG2, -, -, hnobS, -, hj2, -⟩ :=
    advK bs vS regS hneS hlG hlS hsG hsS
  have hsS2 := hnobS nobS
  obtain ⟨hchk, hsG2'⟩ := mark_okS bs hlG2 hsG2 (Option.some_ne_none _)
  rw [checkQ_in_S] at hchk
  obtain ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
    k14, k15⟩ := loop_in bs vF.mu vF vS1 rfl regF regS1 hchk (kS1.nob nobS) hlG2
      (hlF.mono' su hj2) hlS2 hsG2' hsF hsS2
  exact ⟨vF', vS', j', hG', hF', hS', k1, k2, k3, k4, k5, k6, kS1.trans k7, k8, k9,
    k10, k11, k12, k13, k14, by omega⟩

end Loops

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The indices of a root chunk: the split words `lo ≤ i < hi` and the number of words. -/
def rix (lo hi top : ℕ) : Finset ℕ := Finset.Ico lo hi ∪ {top}

/-- A root chunk. -/
def rset (ν : ℕ → ℕ) (lo hi top : ℕ) : Finset ℕ := (rix lo hi top).image ν

theorem rix_card {lo hi top : ℕ} (h : hi ≤ top) : (rix lo hi top).card = hi - lo + 1 := by
  unfold rix
  rw [Finset.card_union_of_disjoint (by simp; omega), Finset.card_singleton, Nat.card_Ico]

theorem rix_bounds {lo hi top j : ℕ} (h1 : j ≤ lo) (h2 : hi ≤ top) (h3 : j ≤ top) :
    ∀ i ∈ rix lo hi top, j ≤ i ∧ i < top + 1 := by
  intro i hi'
  rcases Finset.mem_union.mp hi' with h | h
  · have := Finset.mem_Ico.mp h
    omega
  · have := Finset.mem_singleton.mp h
    omega

theorem rset_sup {ν : ℕ → ℕ} (hν : StrictMono ν) {lo hi top : ℕ} (h : hi ≤ top) :
    (rset ν lo hi top).sup id = ν top :=
  sup_image_top hν _ _ (fun i hi' => by have := Finset.mem_Ico.mp hi'; omega)

theorem mem_rset {ν : ℕ → ℕ} {lo hi top x : ℕ} :
    x ∈ rset ν lo hi top ↔ ∃ i, ((lo ≤ i ∧ i < hi) ∨ i = top) ∧ ν i = x := by
  simp only [rset, rix, Finset.mem_image, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

/-- A fresh tree is exhausted in a game exactly when it has no split words there. -/
theorem exh_root_iff {ν : ℕ → ℕ} (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i) {lo hi top : ℕ}
    (h : hi ≤ top) : TS.exh ⟨some (rset ν lo hi top), [], none, []⟩ ↔ hi ≤ lo := by
  rw [TS.exh_mk_none', rset_sup hν h]
  constructor
  · intro hall
    by_contra hcon
    rcases hall (ν lo) (mem_rset.mpr ⟨lo, Or.inl ⟨le_rfl, by omega⟩, rfl⟩) with h1 | h1
    · have := hpos lo
      simp only [List.length_nil] at h1
      omega
    · have := hν.injective h1
      omega
  · intro hle p hp
    obtain ⟨i, hi', rfl⟩ := mem_rset.mp hp
    rcases hi' with hi' | hi'
    · omega
    · exact Or.inr (by rw [hi'])

namespace TV

/-- A fresh tree with interval root chunks. -/
def root (ν : ℕ → ℕ) (a0 a1 b0 b1 top : ℕ) : TV :=
  ⟨rset ν a0 a1 top, rset ν b0 b1 top, [], none, []⟩

end TV

section RootFacts

variable {ν : ℕ → ℕ} {a0 a1 b0 b1 top : ℕ}

theorem root_reg (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i) (ha : a1 ≤ top) (hb : b1 ≤ top)
    (hab : a1 ≤ b0 + 1) : (TV.root ν a0 a1 b0 b1 top).Reg := by
  have hsa : (rset ν a0 a1 top).sup id = ν top := rset_sup hν ha
  have hsb : (rset ν b0 b1 top).sup id = ν top := rset_sup hν hb
  refine ⟨hsa.trans hsb.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro QA QB he
    cases he
  · intro _
    rfl
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_rset.mp hy
    rcases hi with hi | hi
    · right; right
      intro p hp hplt
      obtain ⟨i', hi', rfl⟩ := mem_rset.mp hp
      rcases hi' with hi' | hi'
      · exact hν.monotone (by omega)
      · have hplt' : ν i' < (rset ν a0 a1 top).sup id := hplt
        rw [hsa, hi'] at hplt'
        exact absurd hplt' (lt_irrefl _)
    · right; left
      change ν i = (rset ν b0 b1 top).sup id
      rw [hsb, hi]
  · intro QA QB he
    cases he
  · intro QA QB he
    cases he
  · change ([] : List (List ℕ)).length < (rset ν a0 a1 top).sup id
    rw [hsa]
    exact hpos top

theorem root_nob (hν : StrictMono ν) (ha : a1 ≤ top) (hab : a1 ≤ b0) :
    (TV.root ν a0 a1 b0 b1 top).NoB := by
  have hsa : (rset ν a0 a1 top).sup id = ν top := rset_sup hν ha
  refine ⟨?_, ?_⟩
  · intro QA QB he
    cases he
  · intro p hp _ hplt hpB
    have hplt' : p < (rset ν a0 a1 top).sup id := hplt
    rw [hsa] at hplt'
    obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
    obtain ⟨i', hi', he⟩ := mem_rset.mp hpB
    have := hν.injective he
    rcases hi with hi | hi
    · rcases hi' with hi' | hi'
      · omega
      · rw [← this, hi'] at hplt'
        exact absurd hplt' (lt_irrefl _)
    · rw [hi] at hplt'
      exact absurd hplt' (lt_irrefl _)

theorem root_junc : (TV.root ν a0 a1 b0 b1 top).Junc := by
  intro QA QB he
  cases he

theorem root_mrg (hν : StrictMono ν) (ha : a1 ≤ top) (hm : b0 + 1 ≤ a1 ∧ a1 ≤ b1) :
    Mrg (rset ν a0 a1 top) (rset ν b0 b1 top) := by
  intro p hp hplt hmax
  rw [rset_sup hν ha] at hplt hmax
  obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
  rcases hi with hi | hi
  · have h1 : ν (a1 - 1) ≤ ν i :=
      hmax _ (mem_rset.mpr ⟨a1 - 1, Or.inl ⟨by omega, by omega⟩, rfl⟩) (hν (by omega))
    have h2 := hν.le_iff_le.mp h1
    exact mem_rset.mpr ⟨i, Or.inl ⟨by omega, by omega⟩, rfl⟩
  · rw [hi] at hplt
    exact absurd hplt (lt_irrefl _)

end RootFacts

theorem TV.not_complete_A {v : TV} (h : v.hd ≠ none) : ¬ v.A.complete := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none => exact absurd rfl h
  | some QQ =>
    intro hc
    have := hc.2.1
    simp [TV.A] at this

theorem TV.not_complete_B {v : TV} (h : v.hd ≠ none) : ¬ v.B.complete := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none => exact absurd rfl h
  | some QQ =>
    intro hc
    have := hc.2.1
    simp [TV.B] at this

theorem complete_mk {P : Finset ℕ} {ws : List (List ℕ)} (h : ws.length = P.sup id) :
    TS.complete ⟨some P, ws, none, []⟩ :=
  ⟨by simp, rfl, by simpa [TS.n] using h⟩

section Events2

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The first tree of a game is completed before the second one. -/
theorem compl_flipF (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o false).afterComplete adj) (hc : ¬ o.complete) :
    stOf adj h = St.q io o a true :=
  (complete_ok bs hl hs).2 hc

/-- The second tree of a game is completed before the first one. -/
theorem compl_flipS (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o true).afterComplete adj) (hc : ¬ o.complete) :
    stOf adj h = St.q io o a false :=
  (complete_ok bs hl hs).2 hc

/-- The second tree of a game is completed after the first one. -/
theorem compl_doneS (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o true).afterComplete adj) (hc : o.complete) :
    adj (ofWords o.words) (ofWords a.words) = true :=
  (complete_ok bs hl hs).1 hc

/-- The first tree of a game is completed after the second one. -/
theorem compl_doneF (bs : BSetup adj σ ν) {j : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {a o : TS} (hs : stOf adj h = (St.q io a o false).afterComplete adj) (hc : o.complete) :
    adj (ofWords a.words) (ofWords o.words) = true :=
  (complete_ok bs hl hs).1 hc

/-- The root chunk of the first tree of a game. -/
theorem rootF1 (bs : BSetup adj σ ν) {io : Bool} {d : ℕ}
    (h0 : (if io then 1 else 0) + 2 * d = σ []) (hd : ¬ (io = true ∧ d = 0)) (I : Finset ℕ)
    (hc : I.card = d + 1) {j j' : ℕ} (hI : ∀ i ∈ I, j ≤ i ∧ i < j') (hj : j ≤ j') :
    ∃ h : Hist, BL adj σ ν j' h ∧
      stOf adj h = St.q io ⟨some (I.image ν), [], none, []⟩ {} false :=
  ⟨_, step_rootF bs.su io d hd (Set.mem_singleton_iff.mpr h0) I hc hI hj⟩

/-- The root chunk of the second tree of a game, with its consistency test. -/
theorem rootS1 (bs : BSetup adj σ ν) {j j' : ℕ} {h : Hist} (hl : BL adj σ ν j h) {io : Bool}
    {o : TS} (hs : stOf adj h = St.q io {} o true) (I : Finset ℕ) (hc : I.card = σ h + 1)
    (hI : ∀ i ∈ I, j ≤ i ∧ i < j') (hj : j ≤ j') :
    ∃ h' : Hist, BL adj σ ν j' h' ∧
      (if o.complete then TS.exh ⟨some (I.image ν), [], none, []⟩
        else St.checkAt io false o ⟨some (I.image ν), [], none, []⟩) ∧
      stOf adj h' = St.q io ⟨some (I.image ν), [], none, []⟩ o true := by
  obtain ⟨hl1, hs1⟩ := step_rootS bs.su hl hs (a := σ h) rfl I hc hI hj
  obtain ⟨h1, h2⟩ := root_ok bs hl1 hs1
  exact ⟨_, hl1, h1, h2⟩

/-- The end of an inside play: the third tree is complete, the first two trees have no
further marks, and it is the turn of the second tree. -/
theorem finish_in (bs : BSetup adj σ ν) {v1d v2c : TV} (reg1d : v1d.Reg) (reg2c : v2c.Reg)
    (hd1d : v1d.hd ≠ none) (ex1dA : v1d.A.exh) (ex1dB : v1d.B.exh) (ex2cA : v2c.A.exh)
    (ex2cB : v2c.B.exh) {P3A P3B : Finset ℕ} {ws3 : List (List ℕ)}
    (hc3A : TS.complete ⟨some P3A, ws3, none, []⟩) (hc3B : TS.complete ⟨some P3B, ws3, none, []⟩)
    {j : ℕ} {e12 e13 e23 : Hist} (hle12 : BL adj σ ν j e12) (hle13 : BL adj σ ν j e13)
    (hle23 : BL adj σ ν j e23) (hse12 : stOf adj e12 = St.q true v2c.A v1d.A true)
    (hse13 : stOf adj e13 = St.q true v1d.B ⟨some P3A, ws3, none, []⟩ false)
    (hse23 : stOf adj e23 = St.q true v2c.B ⟨some P3B, ws3, none, []⟩ false) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  have su := bs.su
  obtain ⟨ws2, j8, q12, q23, hlq12, hlq23, hlen2, hsq12, hsq23, hj8⟩ :=
    fin2 bs v2c reg2c ex2cA ex2cB hle12 hle23 hse12 hse23
  have hsq12' := compl_flipS bs hlq12 hsq12 (TV.not_complete_A hd1d)
  have r23 := compl_doneF bs hlq23 hsq23 hc3B
  obtain ⟨ws1, j9, r12h, r13h, hlr12, hlr13, -, hsr12, hsr13, -⟩ :=
    fin2 bs v1d reg1d ex1dA ex1dB hlq12 (hle13.mono' su hj8) hsq12' hse13
  have r12 := compl_doneF bs hlr12 hsr12 (complete_mk hlen2)
  have r13 := compl_doneF bs hlr13 hsr13 hc3A
  exact ⟨ofWords ws1, ofWords ws2, ofWords ws3, r12, r13, r23⟩

end Events2

end OrdinalPartition

end

section

namespace OrdinalPartition

theorem checkAt_out_F (F S : TS) : St.checkAt false false F S ↔ ¬ S.exh := by
  simp [St.checkAt]

theorem checkAt_in_F (F S : TS) : St.checkAt true false F S ↔ (F.exh ↔ S.exh) := by
  simp [St.checkAt]

theorem not_complete_empty : ¬ ({} : TS).complete := fun h => h.1 rfl

section Outside

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The architect loses an outside declaration with split words. -/
theorem blue_out (bs : BSetup adj σ ν) (d : ℕ) (hd1 : 1 ≤ d) (h0 : 2 * d = σ []) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  have h0' : (if false = true then 1 else 0) + 2 * d = σ [] := by simpa using h0
  -- the first tree
  obtain ⟨h12, hl12, hs12⟩ := rootF1 bs (io := false) h0' (by simp) (rix 0 d (2 * d))
    (by rw [rix_card (by omega)]; omega) (j := 0) (j' := 2 * d + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  obtain ⟨h13, hl13, hs13⟩ := rootF1 bs (io := false) h0' (by simp) (rix d (2 * d) (2 * d))
    (by rw [rix_card (by omega)]; omega) (j := 0) (j' := 2 * d + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have reg1 : (TV.root ν 0 d d (2 * d) (2 * d)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have nob1 : (TV.root ν 0 d d (2 * d) (2 * d)).NoB := root_nob hν (by omega) (by omega)
  have hne1 : ¬ (TV.root ν 0 d d (2 * d) (2 * d)).A.exh := fun h => by
    have := (exh_root_iff hν hpos (lo := 0) (hi := d) (top := 2 * d) (by omega)).mp h
    omega
  obtain ⟨v1a, j1, h12a, h13a, hl12a, hl13a, reg1a, k1a, hd1a, -, hs12a, -, -, hnob1a, -, -, -⟩ :=
    advK bs _ reg1 hne1 hl12 hl13 hs12 hs13
  have hs13a := hnob1a nob1
  have hs12a' : stOf adj h12a = St.q false {} v1a.A true := (mark_ok bs hl12a hs12a).2.2
  -- the second tree
  obtain ⟨D, hDe⟩ : ∃ D, σ h12a = D := ⟨_, rfl⟩
  obtain ⟨h12b, hl12b, hchk2, hs12b⟩ := rootS1 bs hl12a hs12a' (rix j1 (j1 + D) (j1 + D + d))
    (by rw [hDe, rix_card (by omega)]; omega) (j' := j1 + D + d + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (TV.not_complete_A hd1a), checkAt_out_F] at hchk2
  have hD : 1 ≤ D := by
    by_contra hcon
    exact hchk2 ((exh_root_iff hν hpos (by omega)).mpr (by omega))
  obtain ⟨h23, hl23, hs23⟩ := rootF1 bs (io := false) h0' (by simp)
    (rix (j1 + D - 1) (j1 + D + d - 1) (j1 + D + d))
    (by rw [rix_card (by omega)]; omega) (j := j1) (j' := j1 + D + d + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have reg2 : (TV.root ν j1 (j1 + D) (j1 + D - 1) (j1 + D + d - 1) (j1 + D + d)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have mrg2 : Mrg (rset ν j1 (j1 + D) (j1 + D + d))
      (rset ν (j1 + D - 1) (j1 + D + d - 1) (j1 + D + d)) :=
    root_mrg hν (by omega) ⟨by omega, by omega⟩
  -- the game of the first two trees
  obtain ⟨v1b, v2b, j3, h12c, h13b, h23b, hl12c, hl13b, hl23b, reg1b, reg2b, k1b, k2b, hd2b, ex1b,
    ex2b, hs12c, hs13b, -, hjunc2, -⟩ :=
    loop_outS bs v1a (TV.root ν j1 (j1 + D) (j1 + D - 1) (j1 + D + d - 1) (j1 + D + d)) reg1a
      reg2 hchk2 (k1a.nob nob1) hl12b (hl13a.mono' su (by omega)) hl23 hs12b hs13a hs23
  have hs23b := hjunc2 root_junc mrg2
  have hs23b' : stOf adj h23b = St.q false {} v2b.B true := (mark_ok bs hl23b hs23b).2.2
  -- the first tree turns to the third tree
  have hne1s : ¬ v1b.swap.A.exh := by
    rw [TV.swap_A]
    intro h
    have := (exh_root_iff hν hpos (lo := d) (hi := 2 * d) (top := 2 * d) (by omega)).mp
      ((k1a.trans k1b).nbexh nob1 h)
    omega
  obtain ⟨v1c, j4, h13c, h12d, hl13c, hl12d, reg1c, k1c, hd1c, -, hs13c, -, -, hnob1c, -, hj4, -⟩ :=
    advK bs v1b.swap (reg1b.swap_of_exh ex1b) hne1s hl13b hl12c
      (by rw [TV.swap_A]; exact hs13b) (by rw [TV.swap_B]; exact hs12c)
  have hs12d := hnob1c (TV.nob_swap_of_exh reg1b ex1b)
  have hs13c' : stOf adj h13c = St.q false {} v1c.A true := (mark_ok bs hl13c hs13c).2.2
  -- the third tree
  obtain ⟨D13, hD13e⟩ : ∃ D13, σ h13c = D13 := ⟨_, rfl⟩
  obtain ⟨D23, hD23e⟩ : ∃ D23, σ h23b = D23 := ⟨_, rfl⟩
  obtain ⟨h13d, hl13d, hchk13, hs13d⟩ := rootS1 bs hl13c hs13c'
    (rix j4 (j4 + D13) (j4 + D13 + D23))
    (by rw [hD13e, rix_card (by omega)]; omega) (j' := j4 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  obtain ⟨h23c, hl23c, hchk23, hs23c⟩ := rootS1 bs (hl23b.mono' su hj4) hs23b'
    (rix (j4 + D13) (j4 + D13 + D23) (j4 + D13 + D23))
    (by rw [hD23e, rix_card (by omega)]; omega) (j' := j4 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (TV.not_complete_A hd1c), checkAt_out_F] at hchk13
  rw [ite_eq_right (TV.not_complete_B hd2b), checkAt_out_F] at hchk23
  have hD13 : 1 ≤ D13 := by
    by_contra hcon
    exact hchk13 ((exh_root_iff hν hpos (by omega)).mpr (by omega))
  have hD23 : 1 ≤ D23 := by
    by_contra hcon
    exact hchk23 ((exh_root_iff hν hpos (by omega)).mpr (by omega))
  have reg3 : (TV.root ν j4 (j4 + D13) (j4 + D13) (j4 + D13 + D23) (j4 + D13 + D23)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have nob3 : (TV.root ν j4 (j4 + D13) (j4 + D13) (j4 + D13 + D23) (j4 + D13 + D23)).NoB :=
    root_nob hν (by omega) (by omega)
  -- the game of the first and the third tree
  obtain ⟨v1d, v3b, j6, h13e, h12e, h23d, hl13e, hl12e, hl23d, reg1d, reg3b, k1d, k3b, hd3b, ex1d,
    ex3b, hs13e, hs12e, hnob3b, -, -⟩ :=
    loop_outS bs v1c (TV.root ν j4 (j4 + D13) (j4 + D13) (j4 + D13 + D23) (j4 + D13 + D23))
      reg1c reg3 hchk13 (k1c.nob (TV.nob_swap_of_exh reg1b ex1b)) hl13d
      (hl12d.mono' su (by omega)) hl23c hs13d hs12d hs23c
  have hs23d := hnob3b nob3
  -- the first tree is completed
  have bex1d : v1d.B.exh := (k1c.trans k1d).bexh (by rw [TV.swap_B]; exact ex1b)
  obtain ⟨ws1, j7, h13f, h12f, hl13f, hl12f, hlen1, hs13f, hs12f, hj7⟩ :=
    fin2 bs v1d reg1d ex1d bex1d hl13e hl12e hs13e hs12e
  have hs13g := compl_flipF bs hl13f hs13f (TV.not_complete_A hd3b)
  have hs12g := compl_flipF bs hl12f hs12f (TV.not_complete_A hd2b)
  -- the game of the second and the third tree
  have hne3s : ¬ v3b.swap.A.exh := by
    rw [TV.swap_A]
    exact fun h => hchk23 (k3b.nbexh nob3 h)
  obtain ⟨v2c, v3c, j8, h23e, h12h, h13h, hl23e, hl12h, hl13h, reg2c, reg3c, k2c, k3c, hd3c, ex2c,
    ex3c, hs23e, hs12h, hnob3c, -, -⟩ :=
    loop_outS bs v2b.swap v3b.swap (reg2b.swap_of_exh ex2b) (reg3b.swap_of_exh ex3b) hne3s
      (TV.nob_swap_of_exh reg2b ex2b) (hl23d.mono' su hj7) hl12f hl13f
      (by rw [TV.swap_A, TV.swap_A]; exact hs23d) (by rw [TV.swap_B]; exact hs12g)
      (by rw [TV.swap_B]; exact hs13g)
  have hs13h := hnob3c (TV.nob_swap_of_exh reg3b ex3b)
  -- the second tree is completed
  have bex2c : v2c.B.exh := k2c.bexh (by rw [TV.swap_B]; exact ex2b)
  obtain ⟨ws2, j9, h23f, h12i, hl23f, hl12i, hlen2, hs23f, hs12i, hj9⟩ :=
    fin2 bs v2c reg2c ex2c bex2c hl23e hl12h hs23e hs12h
  have hc1B : TS.complete ⟨some v1d.PB, ws1, none, []⟩ :=
    complete_mk (by rw [hlen1]; exact reg1d.n_eq)
  have r12 := compl_doneS bs hl12i hs12i hc1B
  have hs23g := compl_flipF bs hl23f hs23f (TV.not_complete_A hd3c)
  -- the third tree is completed
  have bex3c : v3c.B.exh := k3c.bexh (by rw [TV.swap_B]; exact ex3b)
  obtain ⟨ws3, j10, h23g, h13i, hl23g, hl13i, -, hs23h, hs13i, -⟩ :=
    fin2 bs v3c reg3c ex3c bex3c hl23f (hl13h.mono' su hj9) hs23g hs13h
  have r23 := compl_doneS bs hl23g hs23h (complete_mk hlen2)
  have r13 := compl_doneS bs hl13i hs13i (complete_mk hlen1)
  exact ⟨ofWords ws1, ofWords ws2, ofWords ws3, r12, r13, r23⟩

/-- The architect loses an outside declaration without split words. -/
theorem blue_out0 (bs : BSetup adj σ ν) (h0 : σ [] = 0) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  have h0' : (if false = true then 1 else 0) + 2 * 0 = σ [] := by simpa using h0.symm
  -- the first tree
  obtain ⟨h12, hl12, hs12⟩ := rootF1 bs (io := false) h0' (by simp) (rix 0 0 0)
    (by rw [rix_card (by omega)]) (j := 0) (j' := 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have reg1 : (TV.root ν 0 0 0 0 0).Reg := root_reg hν hpos (by omega) (by omega) (by omega)
  have ex1 : TS.exh ⟨some (rset ν 0 0 0), [], none, []⟩ :=
    (exh_root_iff hν hpos (by omega)).mpr (by omega)
  obtain ⟨ws1, j1, h12a, h13a, hl12a, hl13a, hlen1, hs12a, hs13a, -⟩ :=
    fin2 bs (TV.root ν 0 0 0 0 0) reg1 ex1 ex1 hl12 hl12 hs12 hs12
  have hs12b := compl_flipF bs hl12a hs12a not_complete_empty
  have hs13b := compl_flipF bs hl13a hs13a not_complete_empty
  have hc1 : TS.complete ⟨some (rset ν 0 0 0), ws1, none, []⟩ := complete_mk hlen1
  -- the second tree
  obtain ⟨D, hDe⟩ : ∃ D, σ h12a = D := ⟨_, rfl⟩
  obtain ⟨h12c, hl12c, hchk2, hs12c⟩ := rootS1 bs hl12a hs12b (rix j1 (j1 + D) (j1 + D))
    (by rw [hDe, rix_card (by omega)]; omega) (j' := j1 + D + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_left] at hchk2
  swap
  · exact hc1
  have hD : D = 0 := by
    have := (exh_root_iff hν hpos (lo := j1) (hi := j1 + D) (top := j1 + D) (by omega)).mp hchk2
    omega
  obtain ⟨h23, hl23, hs23⟩ := rootF1 bs (io := false) h0' (by simp) (rix j1 j1 (j1 + D))
    (by rw [rix_card (by omega)]; omega) (j := j1) (j' := j1 + D + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have reg2 : (TV.root ν j1 (j1 + D) j1 j1 (j1 + D)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have ex2B : TS.exh ⟨some (rset ν j1 j1 (j1 + D)), [], none, []⟩ :=
    (exh_root_iff hν hpos (by omega)).mpr (by omega)
  obtain ⟨ws2, j2, h12d, h23a, hl12d, hl23a, hlen2, hs12d, hs23a, hj2⟩ :=
    fin2 bs (TV.root ν j1 (j1 + D) j1 j1 (j1 + D)) reg2 hchk2 ex2B hl12c hl23 hs12c hs23
  have r12 := compl_doneS bs hl12d hs12d hc1
  have hs23b := compl_flipF bs hl23a hs23a not_complete_empty
  have hc2 : TS.complete ⟨some (rset ν j1 j1 (j1 + D)), ws2, none, []⟩ :=
    complete_mk (by rw [hlen2]; exact reg2.n_eq)
  -- the third tree
  obtain ⟨D13, hD13e⟩ : ∃ D13, σ h13a = D13 := ⟨_, rfl⟩
  obtain ⟨D23, hD23e⟩ : ∃ D23, σ h23a = D23 := ⟨_, rfl⟩
  obtain ⟨h13c, hl13c, hchk13, hs13c⟩ := rootS1 bs (hl13a.mono' su (by omega : j1 ≤ j2)) hs13b
    (rix j2 (j2 + D13) (j2 + D13 + D23))
    (by rw [hD13e, rix_card (by omega)]; omega) (j' := j2 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  obtain ⟨h23c, hl23c, hchk23, hs23c⟩ := rootS1 bs hl23a hs23b
    (rix (j2 + D13) (j2 + D13 + D23) (j2 + D13 + D23))
    (by rw [hD23e, rix_card (by omega)]; omega) (j' := j2 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_left] at hchk13
  swap
  · exact hc1
  rw [ite_eq_left] at hchk23
  swap
  · exact hc2
  have reg3 : (TV.root ν j2 (j2 + D13) (j2 + D13) (j2 + D13 + D23) (j2 + D13 + D23)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  obtain ⟨ws3, j3, h13d, h23d, hl13d, hl23d, -, hs13d, hs23d, -⟩ :=
    fin2 bs (TV.root ν j2 (j2 + D13) (j2 + D13) (j2 + D13 + D23) (j2 + D13 + D23)) reg3
      hchk13 hchk23 hl13c hl23c hs13c hs23c
  have r13 := compl_doneS bs hl13d hs13d hc1
  have r23 := compl_doneS bs hl23d hs23d hc2
  exact ⟨ofWords ws1, ofWords ws2, ofWords ws3, r12, r13, r23⟩

end Outside

end OrdinalPartition

end

section

namespace OrdinalPartition

theorem root_nob' {ν : ℕ → ℕ} {a0 a1 b0 b1 top : ℕ} (hν : StrictMono ν) (ha : a1 ≤ top)
    (hdis : ∀ i, a0 ≤ i → i < a1 → b0 ≤ i → i < b1 → False) :
    (TV.root ν a0 a1 b0 b1 top).NoB := by
  have hsa : (rset ν a0 a1 top).sup id = ν top := rset_sup hν ha
  refine ⟨?_, ?_⟩
  · intro QA QB he
    cases he
  · intro p hp _ hplt hpB
    have hplt' : p < (rset ν a0 a1 top).sup id := hplt
    rw [hsa] at hplt'
    obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
    obtain ⟨i', hi', he⟩ := mem_rset.mp hpB
    have := hν.injective he
    rcases hi with hi | hi
    · rcases hi' with hi' | hi'
      · exact hdis i hi.1 hi.2 (by omega) (by omega)
      · rw [← this, hi'] at hplt'
        exact absurd hplt' (lt_irrefl _)
    · rw [hi] at hplt'
      exact absurd hplt' (lt_irrefl _)

/-- The marks of the unique split word of the first tree with respect to the third tree. -/
def ix13 (c a : ℕ) : Finset ℕ := Finset.Ico c (c + a + 1) ∪ {c + 2 * a + 1}

/-- The marks of the unique split word of the first tree with respect to the second tree. -/
def ix12 (c a : ℕ) : Finset ℕ := ({c} ∪ Finset.Ico (c + a + 1) (c + 2 * a + 1)) ∪ {c + 2 * a + 1}

theorem mem_ix13 {c a i : ℕ} : i ∈ ix13 c a ↔ (c ≤ i ∧ i < c + a + 1) ∨ i = c + 2 * a + 1 := by
  simp only [ix13, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

theorem mem_ix12 {c a i : ℕ} :
    i ∈ ix12 c a ↔ i = c ∨ (c + a + 1 ≤ i ∧ i < c + 2 * a + 1) ∨ i = c + 2 * a + 1 := by
  simp only [ix12, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, or_assoc]

theorem ix13_card (c a : ℕ) : (ix13 c a).card = a + 2 := by
  unfold ix13
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    have := Finset.mem_Ico.mp h
    omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem ix12_card (c a : ℕ) : (ix12 c a).card = a + 2 := by
  unfold ix12
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_singleton.mp h
      omega
    · have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr (fun h => by
      have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem ix13_sup {ν : ℕ → ℕ} (hν : StrictMono ν) (c a : ℕ) :
    ((ix13 c a).image ν).sup id = ν (c + 2 * a + 1) :=
  sup_image_top hν _ _ (fun i hi => by have := Finset.mem_Ico.mp hi; omega)

theorem ix12_sup {ν : ℕ → ℕ} (hν : StrictMono ν) (c a : ℕ) :
    ((ix12 c a).image ν).sup id = ν (c + 2 * a + 1) :=
  sup_image_top hν _ _ (fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · have := Finset.mem_singleton.mp h
      omega
    · have := Finset.mem_Ico.mp h
      omega)

section Inside1

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The first tree with one split word: its first mark is a mark of both games. -/
theorem in1_T1 (bs : BSetup adj σ ν) (h0 : σ [] = 3) :
    ∃ (v1 : TV) (j1 : ℕ) (h12 h13 : Hist) (a : ℕ), BL adj σ ν j1 h12 ∧ BL adj σ ν j1 h13 ∧
      v1.Reg ∧ v1.NoB ∧ v1.hd ≠ none ∧ (v1.A.exh ↔ a = 0) ∧ (v1.B.exh ↔ a = 0) ∧
      stOf adj h12 = St.q true {} v1.B true ∧ stOf adj h13 = St.q true {} v1.A true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  obtain ⟨h1, hl1, hs1⟩ := rootF1 bs (io := true) (d := 1) (by rw [h0]; simp) (by simp) (rix 0 1 1)
    (by rw [rix_card (by omega)]) (j := 0) (j' := 2)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have hr : (rset ν 0 1 1).sup id = ν 1 := rset_sup hν (by omega)
  have hν01 : ν 0 < ν 1 := hν (by omega)
  have hp0 := hpos 0
  obtain ⟨hl2, hs2⟩ := fill_run su (ν 0 - 1) hl1 hs1
    (by
      intro i hi1 hi2 hi
      obtain ⟨i', hi', rfl⟩ := mem_rset.mp hi
      simp only [List.length_nil] at hi1 hi2
      rcases hi' with hi' | hi'
      · have : i' = 0 := by omega
        subst this
        omega
      · subst hi'
        omega)
    (by
      change ([] : List (List ℕ)).length + (ν 0 - 1) < (rset ν 0 1 1).sup id
      rw [hr]
      simp only [List.length_nil]
      omega)
  have hlen2 : ([] ++ fillWords ν 2 (ν 0 - 1) : List (List ℕ)).length + 1 = ν 0 := by
    simp only [List.nil_append, fillWords_length]
    omega
  have hjc := le_fillEnd ν 2 (ν 0 - 1)
  generalize fillEnd ν 2 (ν 0 - 1) = c at hl2 hjc
  generalize h1 ++ fillMoves ν 2 (ν 0 - 1) = h1' at hl2 hs2
  generalize ([] ++ fillWords ν 2 (ν 0 - 1) : List (List ℕ)) = ws2 at hs2 hlen2
  obtain ⟨a, hae⟩ : ∃ a, σ h1' = a := ⟨_, rfl⟩
  have hg : ws2.length + 1 ∈ rset ν 0 1 1 ∧ ws2.length + 1 < (rset ν 0 1 1).sup id := by
    rw [hlen2, hr]
    exact ⟨mem_rset.mpr ⟨0, Or.inl ⟨le_rfl, by omega⟩, rfl⟩, hν01⟩
  have hI13 : ∀ i ∈ ix13 c a, c ≤ i ∧ i < c + 2 * a + 2 := by
    intro i hi
    rcases mem_ix13.mp hi with h | h <;> omega
  have hI12 : ∀ i ∈ ix12 c a, c ≤ i ∧ i < c + 2 * a + 2 := by
    intro i hi
    rcases mem_ix12.mp hi with h | h | h <;> omega
  obtain ⟨hl13, hs13⟩ := step_gHdr su hl2 hs2 hg (a := a) (Set.mem_singleton_iff.mpr hae.symm)
    (ix13 c a) (ix13_card c a) hI13 (j' := c + 2 * a + 2) (by omega)
  obtain ⟨hl12, hs12⟩ := step_gHdr su hl2 hs2 hg (a := a) (Set.mem_singleton_iff.mpr hae.symm)
    (ix12 c a) (ix12_card c a) hI12 (j' := c + 2 * a + 2) (by omega)
  have hsup13 := ix13_sup hν c a
  have hsup12 := ix12_sup hν c a
  have hlt : ν c < ν (c + 2 * a + 1) := hν (by omega)
  have hpc := hpos c
  obtain ⟨hl13', hs13'⟩ := run_to_mark su hl13 hs13 (ν c)
    (Finset.mem_image.mpr ⟨c, mem_ix13.mpr (Or.inl ⟨le_rfl, by omega⟩), rfl⟩)
    (by simpa using hpc) (by rw [hsup13]; exact hlt)
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr (hν.monotone (hI13 i hi).1))
  obtain ⟨hl12', hs12'⟩ := run_to_mark su hl12 hs12 (ν c)
    (Finset.mem_image.mpr ⟨c, mem_ix12.mpr (Or.inl rfl), rfl⟩)
    (by simpa using hpc) (by rw [hsup12]; exact hlt)
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr (hν.monotone (hI12 i hi).1))
  simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hl13' hs13' hl12' hs12'
  have hs13'' := (mark_ok bs hl13' hs13').2.2
  have hs12'' := (mark_ok bs hl12' hs12').2.2
  refine ⟨⟨rset ν 0 1 1, rset ν 0 1 1, ws2, some ((ix13 c a).image ν, (ix12 c a).image ν),
    dg ν (c + 2 * a + 2) (ν c)⟩, _, _, _, a, hl12', hl13', ?_, ?_, by simp, ?_, ?_, hs12'', hs13''⟩
  · -- regularity
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro QA QB he
      cases he
      refine ⟨hsup13.trans hsup12.symm, ?_, ?_⟩
      · rw [hsup13, dg_length]
        exact hlt
      · change ws2.length + 1 < (rset ν 0 1 1).sup id
        rw [hlen2, hr]
        exact hν01
    · intro he
      cases he
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_rset.mp hy
      rcases hi with hi | hi
      · left
        have hi0 : i = 0 := by omega
        change ν i ≤ ws2.length + 1
        rw [hlen2, hi0]
      · right; left
        change ν i = (rset ν 0 1 1).sup id
        rw [hr, hi]
    · intro QA QB he y hy
      cases he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rcases mem_ix12.mp hi with h | h | h
      · left
        rw [dg_length, h]
      · right; right
        intro a' ha' ha'lt
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
        rw [hsup13] at ha'lt
        have := hν.lt_iff_lt.mp ha'lt
        rcases mem_ix13.mp hi' with h' | h'
        · exact hν.monotone (by omega)
        · omega
      · right; left
        rw [hsup12, h]
    · intro QA QB he _ p hp
      cases he
      obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
      rcases hi with hi | hi
      · left
        have hi0 : i = 0 := by omega
        change ν i ≤ ws2.length + 1
        rw [hlen2, hi0]
      · right
        change ν i = (rset ν 0 1 1).sup id
        rw [hr, hi]
    · change ws2.length < (rset ν 0 1 1).sup id
      rw [hr]
      omega
  · -- no pending position of both games
    refine ⟨?_, ?_⟩
    · intro QA QB he y hy hcy hylt hyA
      cases he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i', hi', he'⟩ := Finset.mem_image.mp hyA
      have hii := hν.injective he'
      rw [hsup12] at hylt
      have h1 := hν.lt_iff_lt.mp hylt
      have hcy' : (dg ν (c + 2 * a + 2) (ν c)).length < ν i := hcy
      rw [dg_length] at hcy'
      have h2 := hν.lt_iff_lt.mp hcy'
      rcases mem_ix12.mp hi with h | h | h <;> rcases mem_ix13.mp hi' with h' | h' <;> omega
    · intro p hp hwp hplt _
      obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
      have hwp' : ws2.length + 1 < ν i := hwp
      have hplt' : ν i < (rset ν 0 1 1).sup id := hplt
      rw [hr] at hplt'
      rcases hi with hi | hi
      · have hi0 : i = 0 := by omega
        rw [hi0] at hwp'
        omega
      · rw [hi] at hplt'
        exact absurd hplt' (lt_irrefl _)
  · -- exhaustion in the game with the third tree
    change TS.exh ⟨some (rset ν 0 1 1), ws2, some ((ix13 c a).image ν),
      dg ν (c + 2 * a + 2) (ν c)⟩ ↔ a = 0
    rw [TS.exh_mk', hsup13, dg_length]
    constructor
    · intro hex
      rcases hex.2 (ν (c + a)) (Finset.mem_image.mpr
        ⟨c + a, mem_ix13.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) with h | h
      · have := hν.le_iff_le.mp h
        omega
      · have := hν.injective h
        omega
    · intro ha0
      refine ⟨fun p hp => ?_, fun q hq => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
        rcases hi with hi | hi
        · left
          have hi0 : i = 0 := by omega
          rw [hlen2, hi0]
        · right
          rw [hr, hi]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rcases mem_ix13.mp hi with h | h
        · left
          exact hν.monotone (by omega)
        · right
          rw [h]
  · -- exhaustion in the game with the second tree
    change TS.exh ⟨some (rset ν 0 1 1), ws2, some ((ix12 c a).image ν),
      dg ν (c + 2 * a + 2) (ν c)⟩ ↔ a = 0
    rw [TS.exh_mk', hsup12, dg_length]
    constructor
    · intro hex
      by_contra hcon
      rcases hex.2 (ν (c + a + 1)) (Finset.mem_image.mpr
        ⟨c + a + 1, mem_ix12.mpr (Or.inr (Or.inl ⟨by omega, by omega⟩)), rfl⟩) with h | h
      · have := hν.le_iff_le.mp h
        omega
      · have := hν.injective h
        omega
    · intro ha0
      refine ⟨fun p hp => ?_, fun q hq => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := mem_rset.mp hp
        rcases hi with hi | hi
        · left
          have hi0 : i = 0 := by omega
          rw [hlen2, hi0]
        · right
          rw [hr, hi]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rcases mem_ix12.mp hi with h | h | h
        · left
          rw [h]
        · omega
        · right
          rw [h]

theorem TV.swap_hd_ne {v : TV} (h : v.hd ≠ none) : v.swap.hd ≠ none := by
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  cases hd with
  | none => exact absurd rfl h
  | some QQ => simp [TV.swap]

/-- The architect loses an inside declaration with one split word. -/
theorem blue_in1 (bs : BSetup adj σ ν) (h0 : σ [] = 3) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  have h0' : (if true = true then 1 else 0) + 2 * 1 = σ [] := by rw [h0]; simp
  obtain ⟨v1, j1, h12, h13, a, hl12, hl13, reg1, nob1, hd1, hA1, hB1, hs12, hs13⟩ := in1_T1 bs h0
  -- the second tree
  obtain ⟨D, hDe⟩ : ∃ D, σ h12 = D := ⟨_, rfl⟩
  obtain ⟨h12b, hl12b, hchk12, hs12b⟩ := rootS1 bs hl12 hs12 (rix j1 (j1 + D) (j1 + D + 1))
    (by rw [hDe, rix_card (by omega)]; omega) (j' := j1 + D + 2)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (TV.not_complete_B hd1), checkAt_in_F] at hchk12
  have hx12 := exh_root_iff hν hpos (lo := j1) (hi := j1 + D) (top := j1 + D + 1) (by omega)
  have hD0 : a = 0 ↔ D = 0 :=
    ⟨fun h => by have := hx12.mp (hchk12.mp (hB1.mpr h)); omega,
      fun h => hB1.mp (hchk12.mpr (hx12.mpr (by omega)))⟩
  obtain ⟨h23, hl23, hs23⟩ := rootF1 bs (io := true) (d := 1) h0' (by simp)
    (rix j1 (j1 + 1) (j1 + D + 1))
    (by rw [rix_card (by omega)]; omega) (j := j1) (j' := j1 + D + 2)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  have reg2 : (TV.root ν j1 (j1 + 1) j1 (j1 + D) (j1 + D + 1)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have hne2 : ¬ (TV.root ν j1 (j1 + 1) j1 (j1 + D) (j1 + D + 1)).A.exh := fun h => by
    have := (exh_root_iff hν hpos (lo := j1) (hi := j1 + 1) (top := j1 + D + 1) (by omega)).mp h
    omega
  obtain ⟨v2a, j2, h23a, h12c, hl23a, hl12c, reg2a, k2a, hd2a, -, hs23a, hdis2, -, hnob2, hjunc2,
    hj2, -⟩ := advK bs _ reg2 hne2 hl23 hl12b hs23 hs12b
  have hs23a' : stOf adj h23a = St.q true {} v2a.A true := (mark_ok bs hl23a hs23a).2.2
  -- the third tree
  obtain ⟨D13, hD13e⟩ : ∃ D13, σ h13 = D13 := ⟨_, rfl⟩
  obtain ⟨D23, hD23e⟩ : ∃ D23, σ h23a = D23 := ⟨_, rfl⟩
  obtain ⟨h23b, hl23b, hchk23, hs23b⟩ := rootS1 bs hl23a hs23a'
    (rix j2 (j2 + D23) (j2 + D23 + D13))
    (by rw [hD23e, rix_card (by omega)]; omega) (j' := j2 + D23 + D13 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  obtain ⟨h13b, hl13b, hchk13, hs13b⟩ := rootS1 bs (hl13.mono' su (by omega : j1 ≤ j2)) hs13
    (rix (j2 + D23) (j2 + D23 + D13) (j2 + D23 + D13))
    (by rw [hD13e, rix_card (by omega)]; omega) (j' := j2 + D23 + D13 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (TV.not_complete_A hd2a), checkAt_in_F] at hchk23
  rw [ite_eq_right (TV.not_complete_A hd1), checkAt_in_F] at hchk13
  have reg3 : (TV.root ν j2 (j2 + D23) (j2 + D23) (j2 + D23 + D13) (j2 + D23 + D13)).Reg :=
    root_reg hν hpos (by omega) (by omega) (by omega)
  have nob3 : (TV.root ν j2 (j2 + D23) (j2 + D23) (j2 + D23 + D13) (j2 + D23 + D13)).NoB :=
    root_nob hν (by omega) (by omega)
  -- the game of the second and the third tree
  have key23 : ∃ (v2b v3b : TV) (j4 : ℕ) (g23 g12 g13 : Hist), BL adj σ ν j4 g23 ∧
      BL adj σ ν j4 g12 ∧ BL adj σ ν j4 g13 ∧ v2b.Reg ∧ v3b.Reg ∧ v2a.Keep v2b ∧
      (TV.root ν j2 (j2 + D23) (j2 + D23) (j2 + D23 + D13) (j2 + D23 + D13)).Keep v3b ∧
      v2b.hd ≠ none ∧ v2b.A.exh ∧ v3b.A.exh ∧
      stOf adj g23 = St.q true v3b.A v2b.A true ∧ stOf adj g13 = St.q true v3b.B v1.A true ∧
      (1 ≤ D → stOf adj g12 = (St.q true v2b.B v1.B true).afterMark) ∧
      (D = 0 → stOf adj g12 = St.q true v2b.B v1.B true) := by
    have mrg2 : 1 ≤ D → Mrg (rset ν j1 (j1 + 1) (j1 + D + 1)) (rset ν j1 (j1 + D) (j1 + D + 1)) :=
      fun hD => root_mrg hν (by omega) ⟨by omega, by omega⟩
    have nob2 : D = 0 → (TV.root ν j1 (j1 + 1) j1 (j1 + D) (j1 + D + 1)).NoB :=
      fun hD => root_nob' hν (by omega) (fun i _ _ _ _ => by omega)
    by_cases hex : v2a.A.exh
    · refine ⟨v2a, _, _, h23b, h12c, h13b, hl23b, hl12c.mono' su (by omega), hl13b, reg2a, reg3,
        TV.Keep.refl _, TV.Keep.refl _, hd2a, hex, hchk23.mp hex, hs23b, hs13b, ?_, ?_⟩
      · intro hD
        exact hjunc2 root_junc hex (mrg2 hD)
      · intro hD
        exact hnob2 (nob2 hD)
    · have hne3 : ¬ (TV.root ν j2 (j2 + D23) (j2 + D23) (j2 + D23 + D13)
          (j2 + D23 + D13)).A.exh := fun h => hex (hchk23.mpr h)
      have hs12c : stOf adj h12c = St.q true v2a.B v1.B true := by
        rcases hdis2 with ⟨h, -⟩ | h
        · exact absurd h hex
        · exact h
      obtain ⟨v2b, v3b, j4, g23, g12, g13, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
        k14, -⟩ := loop_inS bs v2a _ reg2a reg3 hne3 nob3 hl23b (hl12c.mono' su (by omega)) hl13b
          hs23b hs12c hs13b
      refine ⟨v2b, v3b, j4, g23, g12, g13, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12,
        ?_, ?_⟩
      · intro hD
        exact k14 (k2a.junc root_junc) (by rw [k2a.pa, k2a.pb]; exact mrg2 hD)
      · intro hD
        exact k13 (k2a.nob (nob2 hD))
  obtain ⟨v2b, v3b, j4, g23, g12, g13, hl23c, hl12d, hl13c, reg2b, reg3b, k2b, k3b, hd2b, ex2b,
    ex3b, hs23c, hs13c, hJ12, hN12⟩ := key23
  -- the game of the first and the third tree
  have key13 : ∃ (v1c v3c : TV) (j5 : ℕ) (g13' g12' g23' : Hist), BL adj σ ν j5 g13' ∧
      BL adj σ ν j5 g12' ∧ BL adj σ ν j5 g23' ∧ v1c.Reg ∧ v3c.Reg ∧ v1.Keep v1c ∧
      v3b.swap.Keep v3c ∧ v1c.hd ≠ none ∧ v1c.A.exh ∧ v3c.A.exh ∧
      stOf adj g13' = St.q true v3c.A v1c.A true ∧ stOf adj g23' = St.q true v3c.B v2b.A true ∧
      (1 ≤ D → stOf adj g12' = St.q true v1c.B v2b.B false) ∧
      (D = 0 → stOf adj g12' = St.q true v2b.B v1c.B true) := by
    by_cases hex : v1.A.exh
    · have ha0 : a = 0 := hA1.mp hex
      have hD : D = 0 := hD0.mp ha0
      have hex3 : v3b.swap.A.exh := by
        rw [TV.swap_A]
        exact k3b.bexh (hchk13.mp hex)
      exact ⟨v1, v3b.swap, j4, g13, g12, g23, hl13c, hl12d, hl23c, reg1,
        reg3b.swap_of_exh ex3b, TV.Keep.refl _, TV.Keep.refl _, hd1, hex, hex3,
        by rw [TV.swap_A]; exact hs13c, by rw [TV.swap_B]; exact hs23c, fun h => by omega,
        fun _ => hN12 hD⟩
    · have ha1 : a ≠ 0 := fun h => hex (hA1.mpr h)
      have hD : 1 ≤ D := by
        have := hD0.not.mp ha1
        omega
      have hs12e := hJ12 hD
      obtain ⟨-, hs12f⟩ := mark_okS bs hl12d hs12e (Option.some_ne_none _)
      have hne3 : ¬ v3b.swap.A.exh := by
        rw [TV.swap_A]
        intro h
        exact hex (hchk13.mpr (k3b.nbexh nob3 h))
      obtain ⟨v1c, v3c, j5, g13', g12', g23', m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
        m13, -, -⟩ := loop_inS bs v1 v3b.swap reg1 (reg3b.swap_of_exh ex3b) hne3
          (TV.nob_swap_of_exh reg3b ex3b) hl13c hl12d hl23c
          (by rw [TV.swap_A]; exact hs13c) hs12f (by rw [TV.swap_B]; exact hs23c)
      exact ⟨v1c, v3c, j5, g13', g12', g23', m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
        fun _ => m13 nob1, fun h => by omega⟩
  obtain ⟨v1c, v3c, j5, g13', g12', g23', hl13d, hl12e, hl23d, reg1c, reg3c, k1c, k3c, hd1c, ex1c,
    ex3c, hs13d, hs23d, hF12, hS12⟩ := key13
  -- the third tree is completed
  have bex3c : v3c.B.exh := k3c.bexh (by rw [TV.swap_B]; exact ex3b)
  obtain ⟨ws3, j6, f13, f23, hlf13, hlf23, hlen3, hsf13, hsf23, hj6⟩ :=
    fin2 bs v3c reg3c ex3c bex3c hl13d hl23d hs13d hs23d
  have hsf13' := compl_flipS bs hlf13 hsf13 (TV.not_complete_A hd1c)
  have hsf23' := compl_flipS bs hlf23 hsf23 (TV.not_complete_A hd2b)
  have hc3A : TS.complete ⟨some v3c.PA, ws3, none, []⟩ := complete_mk hlen3
  have hc3B : TS.complete ⟨some v3c.PB, ws3, none, []⟩ :=
    complete_mk (by rw [hlen3]; exact reg3c.n_eq)
  -- the game of the first two trees
  have key12 : ∃ (v1d v2c : TV) (j7 : ℕ) (e12 e13 e23 : Hist), BL adj σ ν j7 e12 ∧
      BL adj σ ν j7 e13 ∧ BL adj σ ν j7 e23 ∧ v1d.Reg ∧ v2c.Reg ∧ v1d.hd ≠ none ∧ v1d.A.exh ∧
      v1d.B.exh ∧ v2c.A.exh ∧ v2c.B.exh ∧ stOf adj e12 = St.q true v2c.A v1d.A true ∧
      stOf adj e13 = St.q true v1d.B ⟨some v3c.PA, ws3, none, []⟩ false ∧
      stOf adj e23 = St.q true v2c.B ⟨some v3c.PB, ws3, none, []⟩ false := by
    rcases Nat.eq_zero_or_pos D with hD | hD
    · have ha0 : a = 0 := hD0.mpr hD
      have ex1B : v1c.B.exh := k1c.bexh (hB1.mpr ha0)
      have ex2B : v2b.B.exh := (k2a.trans k2b).bexh
        ((exh_root_iff hν hpos (lo := j1) (hi := j1 + D) (top := j1 + D + 1) (by omega)).mpr
          (by omega))
      refine ⟨v1c.swap, v2b.swap, j6, g12', f13, f23, hl12e.mono' su hj6, hlf13, hlf23,
        reg1c.swap_of_exh ex1c, reg2b.swap_of_exh ex2b, TV.swap_hd_ne hd1c, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [TV.swap_A]; exact ex1B
      · rw [TV.swap_B]; exact ex1c
      · rw [TV.swap_A]; exact ex2B
      · rw [TV.swap_B]; exact ex2b
      · rw [TV.swap_A, TV.swap_A]; exact hS12 hD
      · rw [TV.swap_B]; exact hsf13'
      · rw [TV.swap_B]; exact hsf23'
    · have hs12g := hF12 hD
      have ha1 : a ≠ 0 := fun h => by
        have := hD0.mp h
        omega
      have hne1 : ¬ v1c.swap.A.exh := by
        rw [TV.swap_A]
        intro h
        exact ha1 (hB1.mp (k1c.nbexh nob1 h))
      obtain ⟨v1d, v2c, j7, e12, e13, e23, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
        -, -⟩ := loop_in bs v1c.swap.mu v1c.swap v2b.swap rfl (reg1c.swap_of_exh ex1c)
          (reg2b.swap_of_exh ex2b) hne1 (TV.nob_swap_of_exh reg2b ex2b)
          (hl12e.mono' su hj6) hlf13 hlf23 (by rw [TV.swap_A, TV.swap_A]; exact hs12g)
          (by rw [TV.swap_B]; exact hsf13') (by rw [TV.swap_B]; exact hsf23')
      exact ⟨v1d, v2c, j7, e12, e13, e23, n1, n2, n3, n4, n5, n8, n9,
        n6.bexh (by rw [TV.swap_B]; exact ex1c), n10,
        n7.bexh (by rw [TV.swap_B]; exact ex2b), n11,
        n13 (TV.nob_swap_of_exh reg1c ex1c), n12⟩
  obtain ⟨v1d, v2c, j7, e12, e13, e23, hle12, hle13, hle23, reg1d, reg2c, hd1d, ex1dA, ex1dB,
    ex2cA, ex2cB, hse12, hse13, hse23⟩ := key12
  exact finish_in bs reg1d reg2c hd1d ex1dA ex1dB ex2cA ex2cB hc3A hc3B hle12 hle13 hle23 hse12
    hse13 hse23

end Inside1

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The index of the last started word. -/
def wix {α : Type} (ws : List (List ℕ)) (hd : Option α) : ℕ :=
  ws.length + (if hd = none then 0 else 1)

@[simp] theorem wix_none {α : Type} (ws : List (List ℕ)) : wix ws (none : Option α) = ws.length :=
    by
  simp [wix]

@[simp] theorem wix_some {α : Type} (ws : List (List ℕ)) (x : α) :
    wix ws (some x) = ws.length + 1 := by
  simp [wix]

/-- The header indices of a split word with `f` marks and `R` reserved positions. -/
def hix (c f R : ℕ) : Finset ℕ := Finset.Ico c (c + f) ∪ {c + f + R}

theorem mem_hix {c f R i : ℕ} : i ∈ hix c f R ↔ (c ≤ i ∧ i < c + f) ∨ i = c + f + R := by
  simp only [hix, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]

theorem hix_card (c f R : ℕ) : (hix c f R).card = f + 1 := by
  unfold hix
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    have := Finset.mem_Ico.mp h
    omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem hix_sup {ν : ℕ → ℕ} (hν : StrictMono ν) (c f R : ℕ) :
    ((hix c f R).image ν).sup id = ν (c + f + R) :=
  sup_image_top hν _ _ (fun i hi => by have := Finset.mem_Ico.mp hi; omega)

section Solo

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The moves `M` replay the words of a tree in every game in which they have no marks. -/
def Pas (adj : Model → Model → Bool) (σ : Hist → ℕ) (ν : ℕ → ℕ) (c0 j n : ℕ)
    (ws : List (List ℕ)) (hm : Option ℕ) (cur : List ℕ) (M : Hist) : Prop :=
  ∀ (hB : Hist) (io' : Bool) (r' : Finset ℕ) (o' : TS) (t' : Bool), BL adj σ ν c0 hB →
    stOf adj hB = St.q io' ⟨some r', [], none, []⟩ o' t' → r'.sup id = n →
    (∀ p ∈ r', p ≤ wix ws hm → False) →
    BL adj σ ν j (hB ++ M) ∧
      stOf adj (hB ++ M) = St.q io' ⟨some r', ws, hm.map (fun m => {m}), cur⟩ o' t'

/-- The moves `Md` replay the digits of the current word under any header without marks
among them. -/
def PasW (adj : Model → Model → Bool) (σ : Hist → ℕ) (ν : ℕ → ℕ) (c1 j : ℕ)
    (ws : List (List ℕ)) (m : ℕ) (cur : List ℕ) (Md : Hist) : Prop :=
  ∀ (hB : Hist) (io' : Bool) (r' H : Finset ℕ) (o' : TS) (t' : Bool), BL adj σ ν c1 hB →
    stOf adj hB = St.q io' ⟨some r', ws, some H, []⟩ o' t' → H.sup id = m →
    (∀ y ∈ H, cur.length < y) →
    BL adj σ ν j (hB ++ Md) ∧ stOf adj (hB ++ Md) = St.q io' ⟨some r', ws, some H, cur⟩ o' t'

theorem Pas.init (c0 n : ℕ) : Pas adj σ ν c0 c0 n [] none [] [] := by
  intro hB io' r' o' t' hl hs _ _
  exact ⟨by simpa using hl, by simpa using hs⟩

theorem Pas.digits (su : Setup adj (fun _ h => {σ h}) ν) {c0 j n : ℕ} {ws : List (List ℕ)}
    {m : ℕ} {cur : List ℕ} {M : Hist} (h : Pas adj σ ν c0 j n ws (some m) cur M) (k : ℕ)
    (hk : cur.length + k < m) :
    Pas adj σ ν c0 (j + k) n ws (some m) (cur ++ dg ν j k) (M ++ digs ν j k) := by
  intro hB io' r' o' t' hl hs hn hpl
  obtain ⟨hl1, hs1⟩ := h hB io' r' o' t' hl hs hn hpl
  have := run_digits su hl1 hs1 k (by simpa using hk)
    (by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Or.inr hk)
  rw [List.append_assoc] at this
  exact this

theorem Pas.endWord (su : Setup adj (fun _ h => {σ h}) ν) {c0 j n : ℕ} {ws : List (List ℕ)}
    {m : ℕ} {cur : List ℕ} {M : Hist} (h : Pas adj σ ν c0 j n ws (some m) cur M)
    (hcm : cur.length < m) (hw : ws.length + 1 < n) :
    Pas adj σ ν c0 (j + (m - cur.length)) n (ws ++ [cur ++ dg ν j (m - cur.length)]) none []
      (M ++ digs ν j (m - cur.length)) := by
  intro hB io' r' o' t' hl hs hn hpl
  have hpl' : ∀ p ∈ r', p ≤ wix ws (some m) → False := by
    intro p hp hle
    apply hpl p hp
    simp only [wix_some] at hle
    simp only [wix_none, List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨hl1, hs1⟩ := h hB io' r' o' t' hl hs hn hpl'
  have := run_to_end su hl1 hs1 (by simpa using hcm)
    (by
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      right
      simp)
    (by rw [hn]; omega)
  simp only [Finset.sup_singleton, id] at this
  rw [List.append_assoc] at this
  exact this

theorem Pas.fill (su : Setup adj (fun _ h => {σ h}) ν) {c0 j n : ℕ} {ws : List (List ℕ)}
    {M : Hist} (h : Pas adj σ ν c0 j n ws none [] M) (k : ℕ) (hlt : ws.length + k < n) :
    Pas adj σ ν c0 (fillEnd ν j k) n (ws ++ fillWords ν j k) none [] (M ++ fillMoves ν j k) := by
  intro hB io' r' o' t' hl hs hn hpl
  simp only [wix_none, List.length_append, fillWords_length] at hpl
  obtain ⟨hl1, hs1⟩ := h hB io' r' o' t' hl hs hn
    (by
      intro p hp hle
      simp only [wix_none] at hle
      exact hpl p hp (by omega))
  have := fill_run su k hl1 hs1 (fun i _ hi2 hi => hpl i hi hi2) (by rw [hn]; exact hlt)
  rw [List.append_assoc] at this
  exact this

theorem Pas.hdr (su : Setup adj (fun _ h => {σ h}) ν) {c0 j n : ℕ} {ws : List (List ℕ)}
    {M : Hist} (h : Pas adj σ ν c0 j n ws none [] M) (i : ℕ) (hji : j ≤ i) :
    Pas adj σ ν c0 (i + 1) n ws (some (ν i)) [] (M ++ [Sum.inr {ν i}]) := by
  intro hB io' r' o' t' hl hs hn hpl
  simp only [wix_some] at hpl
  obtain ⟨hl1, hs1⟩ := h hB io' r' o' t' hl hs hn
    (by
      intro p hp hle
      simp only [wix_none] at hle
      exact hpl p hp (by omega))
  have := step_plainHdr' su hl1 hji hs1 (fun hg => hpl _ hg.1 le_rfl)
  rw [List.append_assoc] at this
  exact this

theorem PasW.init (c1 : ℕ) (ws : List (List ℕ)) (m : ℕ) : PasW adj σ ν c1 c1 ws m [] [] := by
  intro hB io' r' H o' t' hl hs _ _
  exact ⟨by simpa using hl, by simpa using hs⟩

theorem PasW.digits (su : Setup adj (fun _ h => {σ h}) ν) {c1 j : ℕ} {ws : List (List ℕ)}
    {m : ℕ} {cur : List ℕ} {Md : Hist} (h : PasW adj σ ν c1 j ws m cur Md) (k : ℕ)
    (hk : cur.length + k < m) :
    PasW adj σ ν c1 (j + k) ws m (cur ++ dg ν j k) (Md ++ digs ν j k) := by
  intro hB io' r' H o' t' hl hs hH hall
  simp only [List.length_append, dg_length] at hall
  obtain ⟨hl1, hs1⟩ := h hB io' r' H o' t' hl hs hH (fun y hy => by have := hall y hy; omega)
  have := run_digits su hl1 hs1 k (by rw [hH]; exact hk) (fun x hx => Or.inr (hall x hx))
  rw [List.append_assoc] at this
  exact this

/-- The invariant of a tree that is advanced in a single game. -/
structure SoloInv (adj : Model → Model → Bool) (σ : Hist → ℕ) (ν : ℕ → ℕ) (R : ℕ → Hist → ℕ)
    (c0 : ℕ) (P : Finset ℕ) (j : ℕ) (ws : List (List ℕ)) (hd : Option (Finset ℕ))
    (cur : List ℕ) (M : Hist) : Prop where
  lt : wix ws hd < P.sup id
  start : hd = none → cur = []
  pas : Pas adj σ ν c0 j (P.sup id) ws (hd.map (fun Q => Q.sup id)) cur M
  word : ∀ Q, hd = some Q → ∃ (c f s : ℕ) (Ms Md : Hist), 1 ≤ s ∧ s ≤ f ∧
    Q = (hix c f (R (ws.length + 1) Ms)).image ν ∧ cur.length = ν (c + s - 1) ∧
    ws.length + 1 ∈ P ∧ M = Ms ++ [Sum.inr {ν (c + f + R (ws.length + 1) Ms)}] ++ Md ∧
    Pas adj σ ν c0 c (P.sup id) ws none [] Ms ∧
    PasW adj σ ν (c + f + R (ws.length + 1) Ms + 1) j ws (ν (c + f + R (ws.length + 1) Ms))
      cur Md

/-- From the start of a word, the tree runs to the first mark of its next split word. -/
theorem solo_new (bs : BSetup adj σ ν) (R : ℕ → Hist → ℕ) {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {M : Hist} (hlt : ws.length < P.sup id)
    (hpas : Pas adj σ ν c0 j (P.sup id) ws none [] M) {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {o : TS} {t : Bool} (hs : stOf adj h = St.q io ⟨some P, ws, none, []⟩ o t)
    (hp : ∃ p ∈ P, ws.length < p ∧ p < P.sup id) :
    ∃ (ws' : List (List ℕ)) (Q' : Finset ℕ) (cur' : List ℕ) (M' : Hist) (j' : ℕ) (h' : Hist),
      BL adj σ ν j' h' ∧ SoloInv adj σ ν R c0 P j' ws' (some Q') cur' M' ∧
      stOf adj h' = (St.q io ⟨some P, ws', some Q', cur'⟩ o t).afterMark ∧ j ≤ j' ∧
      ws'.length + 1 = nxt P ws.length := by
  have su := bs.su
  have hν := su.mono
  obtain ⟨p0, hp0, hp0l, hp0n⟩ := hp
  obtain ⟨hp1, hp2, hp3⟩ := nxt_spec (S := P) (c := ws.length) hlt
  have hpn : nxt P ws.length < P.sup id := by
    rcases hp3 p0 hp0 with h | h <;> omega
  obtain ⟨hl2, hs2⟩ := fill_run su (nxt P ws.length - ws.length - 1) hl hs
    (by
      intro i hi1 hi2 hi
      rcases hp3 i hi with h | h <;> omega)
    (by omega)
  have hpas2 := hpas.fill su (nxt P ws.length - ws.length - 1) (by omega)
  have hlen2 : (ws ++ fillWords ν j (nxt P ws.length - ws.length - 1)).length + 1 =
      nxt P ws.length := by
    simp only [List.length_append, fillWords_length]
    omega
  have hjc := le_fillEnd ν j (nxt P ws.length - ws.length - 1)
  generalize fillEnd ν j (nxt P ws.length - ws.length - 1) = c at hl2 hpas2 hjc
  generalize h ++ fillMoves ν j (nxt P ws.length - ws.length - 1) = h2 at hl2 hs2
  generalize ws ++ fillWords ν j (nxt P ws.length - ws.length - 1) = ws2 at hs2 hpas2 hlen2
  generalize M ++ fillMoves ν j (nxt P ws.length - ws.length - 1) = Ms at hpas2
  obtain ⟨a, hae⟩ : ∃ a, σ h2 = a := ⟨_, rfl⟩
  obtain ⟨Rv, hRv⟩ : ∃ Rv, R (ws2.length + 1) Ms = Rv := ⟨_, rfl⟩
  have hI : ∀ i ∈ hix c (a + 1) Rv, c ≤ i ∧ i < c + (a + 1) + Rv + 1 := by
    intro i hi
    rcases mem_hix.mp hi with h | h <;> omega
  obtain ⟨hl3, hs3⟩ := step_gHdr su hl2 hs2 ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact hpn⟩
    (a := a) (Set.mem_singleton_iff.mpr hae.symm) (hix c (a + 1) Rv) (hix_card c (a + 1) Rv) hI
    (j' := c + (a + 1) + Rv + 1) (by omega)
  have hsup := hix_sup hν c (a + 1) Rv
  have hlt' : ν c < ν (c + (a + 1) + Rv) := hν (by omega)
  have hpc := su.pos c
  obtain ⟨hl4, hs4⟩ := run_to_mark su hl3 hs3 (ν c)
    (Finset.mem_image.mpr ⟨c, mem_hix.mpr (Or.inl ⟨le_rfl, by omega⟩), rfl⟩)
    (by simpa using hpc) (by rw [hsup]; exact hlt')
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr (hν.monotone (hI i hi).1))
  simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hl4 hs4
  have hpas3 := (hpas2.hdr su (c + (a + 1) + Rv) (by omega)).digits su (ν c)
    (by simpa using hlt')
  have hpasW := (PasW.init (adj := adj) (σ := σ) (ν := ν) (c + (a + 1) + Rv + 1) ws2
    (ν (c + (a + 1) + Rv))).digits su (ν c) (by simpa using hlt')
  simp only [List.nil_append] at hpas3 hpasW
  refine ⟨ws2, _, _, (Ms ++ [Sum.inr {ν (c + (a + 1) + Rv)}]) ++ digs ν (c + (a + 1) + Rv + 1) (ν
    c),
    _, _, hl4, ⟨?_, ?_, ?_, ?_⟩, hs4, by omega, hlen2⟩
  · simp only [wix_some]
    omega
  · intro he
    cases he
  · change Pas adj σ ν c0 _ (P.sup id) ws2 (some (((hix c (a + 1) Rv).image ν).sup id)) _ _
    rw [hsup]
    exact hpas3
  · intro Q hQ
    cases hQ
    refine ⟨c, a + 1, 1, Ms, digs ν (c + (a + 1) + Rv + 1) (ν c), le_rfl, by omega, ?_, ?_, ?_, ?_,
      hpas2, ?_⟩
    · rw [hRv]
    · rw [dg_length, Nat.add_sub_cancel]
    · rw [hlen2]
      exact hp1
    · rw [hRv]
    · rw [hRv]
      exact hpasW

/-- Inside a split word, the tree runs to its next mark. -/
theorem solo_in (bs : BSetup adj σ ν) (R : ℕ → Hist → ℕ) {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {M : Hist}
    (inv : SoloInv adj σ ν R c0 P j ws (some Q) cur M) {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {o : TS} {t : Bool} (hs : stOf adj h = St.q io ⟨some P, ws, some Q, cur⟩ o t)
    (hx : ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id) :
    ∃ (cur' : List ℕ) (M' : Hist) (j' : ℕ) (h' : Hist), BL adj σ ν j' h' ∧
      SoloInv adj σ ν R c0 P j' ws (some Q) cur' M' ∧
      stOf adj h' = (St.q io ⟨some P, ws, some Q, cur'⟩ o t).afterMark ∧ j ≤ j' ∧
      cur.length < cur'.length := by
  have su := bs.su
  have hν := su.mono
  obtain ⟨c, f, s, Ms, Md, hs1, hsf, hQ, hcl, hwP, hM, hpasS, hpasW⟩ := inv.word Q rfl
  obtain ⟨Rv, hRv⟩ : ∃ Rv, R (ws.length + 1) Ms = Rv := ⟨_, rfl⟩
  rw [hRv] at hQ hM hpasW
  have hsup : Q.sup id = ν (c + f + Rv) := by
    rw [hQ]
    exact hix_sup hν c f Rv
  have hsf' : s < f := by
    obtain ⟨x, hxQ, hx1, hx2⟩ := hx
    rw [hQ] at hxQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxQ
    rw [hcl] at hx1
    rw [hsup] at hx2
    have h1 := hν.lt_iff_lt.mp hx1
    have h2 := hν.lt_iff_lt.mp hx2
    rcases mem_hix.mp hi with h | h <;> omega
  have hx0 : ν (c + s) ∈ Q := by
    rw [hQ]
    exact Finset.mem_image.mpr ⟨c + s, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩
  have hc1 : cur.length < ν (c + s) := by
    rw [hcl]
    exact hν (by omega)
  have hc2 : ν (c + s) < ν (c + f + Rv) := hν (by omega)
  obtain ⟨hl1, hs1'⟩ := run_to_mark su hl hs (ν (c + s)) hx0 hc1 (by rw [hsup]; exact hc2)
    (by
      intro y hy
      rw [hQ] at hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      by_cases hle : i ≤ c + s - 1
      · left
        rw [hcl]
        exact hν.monotone hle
      · right
        exact hν.monotone (by omega))
  have hadd : cur.length + (ν (c + s) - cur.length) = ν (c + s) := by omega
  have hpas' := inv.pas.digits su (ν (c + s) - cur.length) (by
    rw [hadd]
    change ν (c + s) < Q.sup id
    rw [hsup]
    exact hc2)
  have hpasW' := hpasW.digits su (ν (c + s) - cur.length) (by rw [hadd]; exact hc2)
  refine ⟨_, M ++ digs ν j (ν (c + s) - cur.length), _, _, hl1, ⟨?_, ?_, hpas', ?_⟩, hs1',
    by omega, ?_⟩
  · exact inv.lt
  · intro he
    cases he
  · intro Q' hQ'
    cases hQ'
    refine ⟨c, f, s + 1, Ms, Md ++ digs ν j (ν (c + s) - cur.length), by omega, by omega, ?_, ?_,
      hwP, ?_, hpasS, ?_⟩
    · rw [hRv]
      exact hQ
    · rw [List.length_append, dg_length, hadd]
      congr 1
    · rw [hRv, hM, List.append_assoc]
    · rw [hRv]
      exact hpasW'
  · rw [List.length_append, dg_length]
    omega

/-- The tree runs to its next mark. -/
theorem solo_adv (bs : BSetup adj σ ν) (R : ℕ → Hist → ℕ) {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {hd : Option (Finset ℕ)} {cur : List ℕ} {M : Hist}
    (inv : SoloInv adj σ ν R c0 P j ws hd cur M) {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {o : TS} {t : Bool} (hs : stOf adj h = St.q io ⟨some P, ws, hd, cur⟩ o t)
    (hpend : (∃ Q, hd = some Q ∧ ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id) ∨
      (∃ p ∈ P, wix ws hd < p ∧ p < P.sup id)) :
    ∃ (ws' : List (List ℕ)) (Q' : Finset ℕ) (cur' : List ℕ) (M' : Hist) (j' : ℕ) (h' : Hist),
      BL adj σ ν j' h' ∧ SoloInv adj σ ν R c0 P j' ws' (some Q') cur' M' ∧
      stOf adj h' = (St.q io ⟨some P, ws', some Q', cur'⟩ o t).afterMark ∧ j ≤ j' ∧
      (∀ p ∈ P, wix ws hd < p → p < P.sup id → ws'.length + 1 ≤ p) ∧
      ((ws' = ws ∧ hd = some Q' ∧ cur.length < cur'.length) ∨ wix ws hd < ws'.length + 1) ∧
      ((∃ Q, hd = some Q ∧ ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id) → ws' = ws) := by
  have su := bs.su
  have hν := su.mono
  cases hd with
  | none =>
    have hcur : cur = [] := inv.start rfl
    subst hcur
    have hlt : ws.length < P.sup id := by simpa using inv.lt
    have hp : ∃ p ∈ P, ws.length < p ∧ p < P.sup id := by
      rcases hpend with ⟨Q, hQ, -⟩ | hp
      · cases hQ
      · simpa using hp
    obtain ⟨ws', Q', cur', M', j', h', g1, g2, g3, g4, g5⟩ :=
      solo_new bs R hlt inv.pas hl hs hp
    obtain ⟨hn1, hn2, hn3⟩ := nxt_spec (S := P) (c := ws.length) hlt
    refine ⟨ws', Q', cur', M', j', h', g1, g2, g3, g4, ?_, Or.inr ?_, ?_⟩
    · intro p hp hwp _
      simp only [wix_none] at hwp
      rcases hn3 p hp with h | h <;> omega
    · simp only [wix_none]
      omega
    · rintro ⟨Q, hQ, -⟩
      cases hQ
  | some Q =>
    by_cases hx : ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id
    · obtain ⟨cur', M', j', h', g1, g2, g3, g4, g5⟩ := solo_in bs R inv hl hs hx
      refine ⟨ws, Q, cur', M', j', h', g1, g2, g3, g4, ?_, Or.inl ⟨rfl, rfl, g5⟩, fun _ => rfl⟩
      intro p _ hwp _
      simp only [wix_some] at hwp
      omega
    · have hp : ∃ p ∈ P, ws.length + 1 < p ∧ p < P.sup id := by
        rcases hpend with ⟨Q', hQ', hx'⟩ | hp
        · cases hQ'
          exact absurd hx' hx
        · simpa using hp
      obtain ⟨c, f, s, Ms, Md, hs1, hsf, hQ, hcl, hwP, hM, hpasS, hpasW⟩ := inv.word Q rfl
      have hsup : Q.sup id = ν (c + f + R (ws.length + 1) Ms) := by
        rw [hQ]
        exact hix_sup hν c f _
      have hcm : cur.length < Q.sup id := by
        rw [hsup, hcl]
        exact hν (by omega)
      have hQall : ∀ y ∈ Q, y ≤ cur.length ∨ y = Q.sup id := by
        intro y hy
        by_contra hcon
        push Not at hcon
        have hle : y ≤ Q.sup id := Finset.le_sup (f := id) hy
        exact hx ⟨y, hy, hcon.1, by omega⟩
      have hwlt : ws.length + 1 < P.sup id := by simpa using inv.lt
      obtain ⟨hl1, hs1'⟩ := run_to_end su hl hs hcm hQall (by omega)
      have hpas1 := inv.pas.endWord su hcm hwlt
      have hlen1 : (ws ++ [cur ++ dg ν j (Q.sup id - cur.length)]).length = ws.length + 1 := by
        simp
      obtain ⟨ws', Q', cur', M', j', h', g1, g2, g3, g4, g5⟩ :=
        solo_new bs R (by rw [hlen1]; exact hwlt) hpas1 hl1 hs1' (by rw [hlen1]; exact hp)
      rw [hlen1] at g5
      obtain ⟨hn1, hn2, hn3⟩ := nxt_spec (S := P) (c := ws.length + 1) hwlt
      refine ⟨ws', Q', cur', M', j', h', g1, g2, g3, by omega, ?_, Or.inr ?_, ?_⟩
      · intro p hp hwp _
        simp only [wix_some] at hwp
        rcases hn3 p hp with h | h <;> omega
      · simp only [wix_some]
        omega
      · rintro ⟨Q', hQ', hx'⟩
        cases hQ'
        exact absurd hx' hx

theorem Pas.mono (su : Setup adj (fun _ h => {σ h}) ν) {c0 j j' n : ℕ} {ws : List (List ℕ)}
    {hm : Option ℕ} {cur : List ℕ} {M : Hist} (h : Pas adj σ ν c0 j n ws hm cur M)
    (hj : j ≤ j') : Pas adj σ ν c0 j' n ws hm cur M := by
  intro hB io' r' o' t' hl hs hn hpl
  obtain ⟨hl1, hs1⟩ := h hB io' r' o' t' hl hs hn hpl
  exact ⟨hl1.mono' su hj, hs1⟩

theorem PasW.mono (su : Setup adj (fun _ h => {σ h}) ν) {c1 j j' : ℕ} {ws : List (List ℕ)}
    {m : ℕ} {cur : List ℕ} {Md : Hist} (h : PasW adj σ ν c1 j ws m cur Md) (hj : j ≤ j') :
    PasW adj σ ν c1 j' ws m cur Md := by
  intro hB io' r' H o' t' hl hs hH hall
  obtain ⟨hl1, hs1⟩ := h hB io' r' H o' t' hl hs hH hall
  exact ⟨hl1.mono' su hj, hs1⟩

theorem SoloInv.mono (su : Setup adj (fun _ h => {σ h}) ν) {R : ℕ → Hist → ℕ} {c0 : ℕ}
    {P : Finset ℕ} {j j' : ℕ} {ws : List (List ℕ)} {hd : Option (Finset ℕ)} {cur : List ℕ}
    {M : Hist} (inv : SoloInv adj σ ν R c0 P j ws hd cur M) (hj : j ≤ j') :
    SoloInv adj σ ν R c0 P j' ws hd cur M := by
  refine ⟨inv.lt, inv.start, inv.pas.mono su hj, ?_⟩
  intro Q hQ
  obtain ⟨c, f, s, Ms, Md, h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv.word Q hQ
  exact ⟨c, f, s, Ms, Md, h1, h2, h3, h4, h5, h6, h7, h8.mono su hj⟩

theorem SoloInv.cur_lt (hν : StrictMono ν) {R : ℕ → Hist → ℕ} {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {Q : Finset ℕ} {cur : List ℕ} {M : Hist}
    (inv : SoloInv adj σ ν R c0 P j ws (some Q) cur M) : cur.length < Q.sup id := by
  obtain ⟨c, f, s, Ms, Md, h1, h2, h3, h4, -⟩ := inv.word Q rfl
  rw [h3, hix_sup hν, h4]
  exact hν (by omega)

end Solo

theorem pend_of_not_exh {P : Finset ℕ} {ws : List (List ℕ)} {hd : Option (Finset ℕ)}
    {cur : List ℕ} (h : ¬ TS.exh ⟨some P, ws, hd, cur⟩) :
    (∃ Q, hd = some Q ∧ ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id) ∨
      (∃ p ∈ P, wix ws hd < p ∧ p < P.sup id) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply h
  cases hd with
  | none =>
    rw [TS.exh_mk_none']
    intro p hp
    by_contra hc
    push Not at hc
    have hle : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have := h2 p hp (by simpa using hc.1)
    omega
  | some Q =>
    rw [TS.exh_mk']
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · by_contra hc
      push Not at hc
      have hle : p ≤ P.sup id := Finset.le_sup (f := id) hp
      have := h2 p hp (by simpa using hc.1)
      omega
    · by_contra hc
      push Not at hc
      have hle : q ≤ Q.sup id := Finset.le_sup (f := id) hq
      have := h1 Q rfl q hq hc.1
      omega

theorem not_exh_of_pend_root {P : Finset ℕ} {ws : List (List ℕ)} {hd : Option (Finset ℕ)}
    {cur : List ℕ} (h : ∃ p ∈ P, wix ws hd < p ∧ p < P.sup id) :
    ¬ TS.exh ⟨some P, ws, hd, cur⟩ := by
  obtain ⟨p, hp, h1, h2⟩ := h
  intro hex
  cases hd with
  | none =>
    rw [TS.exh_mk_none'] at hex
    simp only [wix_none] at h1
    rcases hex p hp with h | h <;> omega
  | some Q =>
    rw [TS.exh_mk'] at hex
    simp only [wix_some] at h1
    rcases hex.1 p hp with h | h <;> omega

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The progress measure of a tree that is advanced in a single game. -/
def smu (P : Finset ℕ) (ws : List (List ℕ)) (hd : Option (Finset ℕ)) (cur : List ℕ) : ℕ ×ₗ ℕ :=
  toLex (P.sup id - wix ws hd, (hd.map (fun Q => Q.sup id)).getD 0 - cur.length)

section PhaseOne

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The first phase of an inside game: the first tree makes its marks below a limit, and the
second tree answers all of them but the last one. -/
theorem loopB1 (bs : BSetup adj σ ν) (R1 R2 : ℕ → Hist → ℕ) {c01 c02 : ℕ} {P1 P2 : Finset ℕ}
    (L : ℕ) (hL : ∃ pB ∈ P1, L ≤ pB ∧ pB < P1.sup id) (m : ℕ ×ₗ ℕ) :
    ∀ {j : ℕ} {ws1 : List (List ℕ)} {hd1 : Option (Finset ℕ)} {cur1 : List ℕ} {M1 : Hist}
      {ws2 : List (List ℕ)} {hd2 : Option (Finset ℕ)} {cur2 : List ℕ} {M2 : Hist} {h : Hist},
      smu P1 ws1 hd1 cur1 = m →
      SoloInv adj σ ν R1 c01 P1 j ws1 hd1 cur1 M1 → SoloInv adj σ ν R2 c02 P2 j ws2 hd2 cur2 M2 →
      BL adj σ ν j h →
      stOf adj h = St.q true ⟨some P1, ws1, hd1, cur1⟩ ⟨some P2, ws2, hd2, cur2⟩ false →
      wix ws1 hd1 < L →
      ((∃ Q, hd1 = some Q ∧ ∃ x ∈ Q, cur1.length < x ∧ x < Q.sup id) ∨
        (∃ p ∈ P1, wix ws1 hd1 < p ∧ p < L)) →
      ∃ (j' : ℕ) (ws1' : List (List ℕ)) (Q1' : Finset ℕ) (cur1' : List ℕ) (M1' : Hist)
        (ws2' : List (List ℕ)) (hd2' : Option (Finset ℕ)) (cur2' : List ℕ) (M2' : Hist)
        (h' : Hist), BL adj σ ν j' h' ∧
        SoloInv adj σ ν R1 c01 P1 j' ws1' (some Q1') cur1' M1' ∧
        SoloInv adj σ ν R2 c02 P2 j' ws2' hd2' cur2' M2' ∧
        stOf adj h' =
          St.q true ⟨some P2, ws2', hd2', cur2'⟩ ⟨some P1, ws1', some Q1', cur1'⟩ true ∧
        ¬ ((∃ x ∈ Q1', cur1'.length < x ∧ x < Q1'.sup id) ∨
          (∃ p ∈ P1, ws1'.length + 1 < p ∧ p < L)) ∧
        ws1'.length + 1 < L ∧ ¬ TS.exh ⟨some P2, ws2', hd2', cur2'⟩ ∧ j ≤ j' := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  intro j ws1 hd1 cur1 M1 ws2 hd2 cur2 M2 h hm inv1 inv2 hl hs hwL pend1
  have su := bs.su
  have hν := su.mono
  obtain ⟨pB, hpB, hLpB, hpBlt⟩ := hL
  have hpend : (∃ Q, hd1 = some Q ∧ ∃ x ∈ Q, cur1.length < x ∧ x < Q.sup id) ∨
      (∃ p ∈ P1, wix ws1 hd1 < p ∧ p < P1.sup id) :=
    pend1.imp id (fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, h1, by omega⟩)
  obtain ⟨ws1a, Q1a, cur1a, M1a, j1, h1, hl1, inv1a, hs1, hj1, hskip, hprog, hstay⟩ :=
    solo_adv bs R1 inv1 hl hs hpend
  have hw1 : ws1a.length + 1 < L := by
    rcases pend1 with ⟨Q, hQ, hx⟩ | ⟨p, hp, hp1, hp2⟩
    · have hws := hstay ⟨Q, hQ, hx⟩
      rw [hws]
      rw [hQ] at hwL
      simpa using hwL
    · exact lt_of_le_of_lt (hskip p hp hp1 (by omega)) hp2
  obtain ⟨hchk, hs1'⟩ := mark_okF bs hl1 hs1 (Option.some_ne_none _)
  rw [checkQ_in_F] at hchk
  have hne1 : ¬ TS.exh ⟨some P1, ws1a, some Q1a, cur1a⟩ :=
    not_exh_of_pend_root ⟨pB, hpB, by simp only [wix_some]; omega, hpBlt⟩
  have hne2 : ¬ TS.exh ⟨some P2, ws2, hd2, cur2⟩ := fun h => hne1 (hchk.mpr h)
  by_cases pend1a : (∃ x ∈ Q1a, cur1a.length < x ∧ x < Q1a.sup id) ∨
      (∃ p ∈ P1, ws1a.length + 1 < p ∧ p < L)
  · obtain ⟨ws2a, Q2a, cur2a, M2a, j2, h2, hl2, inv2a, hs2, hj2, -, -, -⟩ :=
      solo_adv bs R2 (inv2.mono su hj1) hl1 hs1' (pend_of_not_exh hne2)
    obtain ⟨-, hs2'⟩ := mark_okS bs hl2 hs2 (Option.some_ne_none _)
    have hdec : smu P1 ws1a (some Q1a) cur1a < m := by
      rw [← hm]
      rcases hprog with ⟨hws, hhd, hcl⟩ | hlt
      · subst hws
        subst hhd
        apply Prod.Lex.toLex_lt_toLex.mpr
        right
        refine ⟨rfl, ?_⟩
        change Q1a.sup id - cur1a.length < Q1a.sup id - cur1.length
        have := inv1a.cur_lt hν
        omega
      · apply Prod.Lex.toLex_lt_toLex.mpr
        left
        change P1.sup id - wix ws1a (some Q1a) < P1.sup id - wix ws1 hd1
        have := inv1a.lt
        simp only [wix_some] at this ⊢
        omega
    obtain ⟨j', ws1', Q1', cur1', M1', ws2', hd2', cur2', M2', h', k1, k2, k3, k4, k5, k6, k7,
      k8⟩ := ih _ hdec rfl (inv1a.mono su hj2) inv2a hl2 hs2' (by simpa using hw1)
        (pend1a.imp (fun ⟨x, hx⟩ => ⟨Q1a, rfl, x, hx⟩)
          (fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, by simpa using h1, h2⟩))
    exact ⟨j', ws1', Q1', cur1', M1', ws2', hd2', cur2', M2', h', k1, k2, k3, k4, k5, k6, k7,
      by omega⟩
  · exact ⟨j1, ws1a, Q1a, cur1a, M1a, ws2, hd2, cur2, M2, h1, hl1, inv1a, inv2.mono su hj1, hs1',
      pend1a, hw1, hne2, hj1⟩

end PhaseOne

end OrdinalPartition

end

section

namespace OrdinalPartition

theorem lt_mul_of {i D d : ℕ} (h : i < D) : i * d + d ≤ D * d := by
  have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

/-- The root indices of the second tree with respect to the first tree. -/
def t2ix (c2 d D : ℕ) : Finset ℕ := (Finset.range D).image (fun i => c2 + i * d) ∪ {c2 + D * d}

theorem mem_t2ix {c2 d D x : ℕ} :
    x ∈ t2ix c2 d D ↔ (∃ i, i < D ∧ c2 + i * d = x) ∨ x = c2 + D * d := by
  simp only [t2ix, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]

theorem t2ix_card {c2 d D : ℕ} (hd : 1 ≤ d) : (t2ix c2 d D).card = D + 1 := by
  unfold t2ix
  rw [Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_image_of_injective,
    Finset.card_range]
  · intro a b hab
    have hab' : c2 + a * d = c2 + b * d := hab
    have : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · rw [Finset.disjoint_singleton_right]
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    have := lt_mul_of (d := d) (Finset.mem_range.mp hi)
    have he' : c2 + i * d = c2 + D * d := he
    omega

theorem t2ix_sup {ν : ℕ → ℕ} (hν : StrictMono ν) {c2 d D : ℕ} (hd : 1 ≤ d) :
    ((t2ix c2 d D).image ν).sup id = ν (c2 + D * d) :=
  sup_image_top hν _ _ (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := lt_mul_of (d := d) (Finset.mem_range.mp hi)
    omega)

/-- The header indices of the junction word of the second tree in its game with the third
tree. -/
def jix (c f s R : ℕ) : Finset ℕ := ({c + s} ∪ Finset.Ico (c + f) (c + f + R)) ∪ {c + f + R}

theorem mem_jix {c f s R i : ℕ} :
    i ∈ jix c f s R ↔ i = c + s ∨ (c + f ≤ i ∧ i < c + f + R) ∨ i = c + f + R := by
  simp only [jix, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, or_assoc]

theorem jix_card {c f s R : ℕ} (hs : s < f) : (jix c f s R).card = R + 2 := by
  unfold jix
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_singleton.mp h
      omega
    · have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr (fun h => by
      have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem jix_sup {ν : ℕ → ℕ} (hν : StrictMono ν) {c f s R : ℕ} (hs : s < f) :
    ((jix c f s R).image ν).sup id = ν (c + f + R) :=
  sup_image_top hν _ _ (fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · have := Finset.mem_singleton.mp h
      omega
    · have := Finset.mem_Ico.mp h
      omega)

/-- The start of the candidate history of the second tree in its game with the third tree. -/
def base23 (ν : ℕ → ℕ) (d c2 D i : ℕ) : Hist :=
  [Sum.inl ((if (true : Bool) then 1 else 0) + 2 * d)] ++
    [Sum.inr ((rix (c2 + i * d) (c2 + i * d + d) (c2 + D * d)).image ν)]

section Junction

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

theorem base23_spec (bs : BSetup adj σ ν) {d c2 D i : ℕ} (hd : 1 ≤ d) (h0 : 1 + 2 * d = σ [])
    (hi : i < D) : BL adj σ ν (c2 + D * d + 1) (base23 ν d c2 D i) ∧
      stOf adj (base23 ν d c2 D i) =
        St.q true ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)), [], none, []⟩ {}
          false := by
  have h1 := lt_mul_of (d := d) hi
  exact step_rootF bs.su true d (by simp; omega) (Set.mem_singleton_iff.mpr (by simpa using h0))
    (rix (c2 + i * d) (c2 + i * d + d) (c2 + D * d)) (by rw [rix_card (by omega)]; omega)
    (j := c2) (rix_bounds (by omega) (by omega) (by omega)) (by omega)

/-- A two-game step inside a word: the tree runs to a mark of the first game. -/
theorem adv_in (bs : BSetup adj σ ν) {PA PB : Finset ℕ} {ws : List (List ℕ)} {QA QB : Finset ℕ}
    {cur : List ℕ} (hm : QA.sup id = QB.sup id) (x : ℕ) (hx : x ∈ QA) (hcx : cur.length < x)
    (hxm : x < QA.sup id) (hA : ∀ y ∈ QA, y ≤ cur.length ∨ x ≤ y)
    (hB : ∀ y ∈ QB, y ≤ cur.length ∨ x ≤ y) {j : ℕ} {gA gB : Hist} (hlA : BL adj σ ν j gA)
    (hlB : BL adj σ ν j gB) {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj gA = St.q io ⟨some PA, ws, some QA, cur⟩ oA tA)
    (hsB : stOf adj gB = St.q io ⟨some PB, ws, some QB, cur⟩ oB tB) :
    ∃ (cur' : List ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧
      cur'.length = x ∧ j ≤ j' ∧
      stOf adj gA' = (St.q io ⟨some PA, ws, some QA, cur'⟩ oA tA).afterMark ∧
      stOf adj gB' = if x ∈ QB then (St.q io ⟨some PB, ws, some QB, cur'⟩ oB tB).afterMark
        else St.q io ⟨some PB, ws, some QB, cur'⟩ oB tB := by
  have su := bs.su
  obtain ⟨hlA1, hsA1⟩ := run_to_mark su hlA hsA x hx hcx hxm hA
  obtain ⟨hlB1, hsB1⟩ := play_digits su hlB hsB x hcx (by rw [← hm]; exact hxm) hB
  refine ⟨_, _, _, _, hlA1, hlB1, ?_, by omega, hsA1, hsB1⟩
  rw [List.length_append, dg_length]
  omega

/-- From the start of a word, the tree creates its next split word. -/
theorem solo_hdr (bs : BSetup adj σ ν) (R : ℕ → Hist → ℕ) {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {M : Hist} (hlt : ws.length < P.sup id)
    (hpas : Pas adj σ ν c0 j (P.sup id) ws none [] M) {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {o : TS} {t : Bool} (hs : stOf adj h = St.q io ⟨some P, ws, none, []⟩ o t)
    (hp : ∃ p ∈ P, ws.length < p ∧ p < P.sup id) :
    ∃ (ws' : List (List ℕ)) (c f : ℕ) (Ms : Hist) (h' : Hist),
      BL adj σ ν (c + f + R (ws'.length + 1) Ms + 1) h' ∧ j ≤ c ∧ 1 ≤ f ∧
      stOf adj h' =
        St.q io ⟨some P, ws', some ((hix c f (R (ws'.length + 1) Ms)).image ν), []⟩ o t ∧
      ws'.length + 1 ∈ P ∧ ws'.length + 1 < P.sup id ∧
      Pas adj σ ν c0 c (P.sup id) ws' none [] Ms := by
  have su := bs.su
  obtain ⟨p0, hp0, hp0l, hp0n⟩ := hp
  obtain ⟨hp1, hp2, hp3⟩ := nxt_spec (S := P) (c := ws.length) hlt
  have hpn : nxt P ws.length < P.sup id := by
    rcases hp3 p0 hp0 with h | h <;> omega
  obtain ⟨hl2, hs2⟩ := fill_run su (nxt P ws.length - ws.length - 1) hl hs
    (by
      intro i hi1 hi2 hi
      rcases hp3 i hi with h | h <;> omega)
    (by omega)
  have hpas2 := hpas.fill su (nxt P ws.length - ws.length - 1) (by omega)
  have hlen2 : (ws ++ fillWords ν j (nxt P ws.length - ws.length - 1)).length + 1 =
      nxt P ws.length := by
    simp only [List.length_append, fillWords_length]
    omega
  have hjc := le_fillEnd ν j (nxt P ws.length - ws.length - 1)
  generalize fillEnd ν j (nxt P ws.length - ws.length - 1) = c at hl2 hpas2 hjc
  generalize h ++ fillMoves ν j (nxt P ws.length - ws.length - 1) = h2 at hl2 hs2
  generalize ws ++ fillWords ν j (nxt P ws.length - ws.length - 1) = ws2 at hs2 hpas2 hlen2
  generalize M ++ fillMoves ν j (nxt P ws.length - ws.length - 1) = Ms at hpas2
  obtain ⟨a, hae⟩ : ∃ a, σ h2 = a := ⟨_, rfl⟩
  have hI : ∀ i ∈ hix c (a + 1) (R (ws2.length + 1) Ms),
      c ≤ i ∧ i < c + (a + 1) + R (ws2.length + 1) Ms + 1 := by
    intro i hi
    rcases mem_hix.mp hi with h | h <;> omega
  obtain ⟨hl3, hs3⟩ := step_gHdr su hl2 hs2 ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact hpn⟩
    (a := a) (Set.mem_singleton_iff.mpr hae.symm) (hix c (a + 1) (R (ws2.length + 1) Ms))
    (hix_card c (a + 1) _) hI (j' := c + (a + 1) + R (ws2.length + 1) Ms + 1) (by omega)
  exact ⟨ws2, c, a + 1, Ms, _, hl3, hjc, by omega, hs3, by rw [hlen2]; exact hp1,
    by rw [hlen2]; exact hpn, hpas2⟩

/-- The tree is brought into a split word with a pending mark, without making that mark. -/
theorem solo_prep (bs : BSetup adj σ ν) (R : ℕ → Hist → ℕ) {c0 : ℕ} {P : Finset ℕ} {j : ℕ}
    {ws : List (List ℕ)} {hd : Option (Finset ℕ)} {cur : List ℕ} {M : Hist}
    (inv : SoloInv adj σ ν R c0 P j ws hd cur M) {h : Hist} (hl : BL adj σ ν j h)
    {io : Bool} {o : TS} {t : Bool} (hs : stOf adj h = St.q io ⟨some P, ws, hd, cur⟩ o t)
    (hpend : (∃ Q, hd = some Q ∧ ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id) ∨
      (∃ p ∈ P, wix ws hd < p ∧ p < P.sup id)) :
    ∃ (ws' : List (List ℕ)) (cur' : List ℕ) (c f s : ℕ) (Ms Md : Hist) (j' : ℕ) (h' : Hist),
      BL adj σ ν j' h' ∧ j ≤ j' ∧ s < f ∧
      stOf adj h' =
        St.q io ⟨some P, ws', some ((hix c f (R (ws'.length + 1) Ms)).image ν), cur'⟩ o t ∧
      cur'.length < ν (c + s) ∧ (∀ i, c ≤ i → i < c + s → ν i ≤ cur'.length) ∧
      ws'.length + 1 ∈ P ∧ ws'.length + 1 < P.sup id ∧
      Pas adj σ ν c0 c (P.sup id) ws' none [] Ms ∧
      PasW adj σ ν (c + f + R (ws'.length + 1) Ms + 1) j' ws'
        (ν (c + f + R (ws'.length + 1) Ms)) cur' Md := by
  have su := bs.su
  have hν := su.mono
  -- the case of a word start
  have start : ∀ {j1 : ℕ} {ws1 : List (List ℕ)} {M1 : Hist} {h1 : Hist}, j ≤ j1 →
      ws1.length < P.sup id → Pas adj σ ν c0 j1 (P.sup id) ws1 none [] M1 → BL adj σ ν j1 h1 →
      stOf adj h1 = St.q io ⟨some P, ws1, none, []⟩ o t →
      (∃ p ∈ P, ws1.length < p ∧ p < P.sup id) →
      ∃ (ws' : List (List ℕ)) (cur' : List ℕ) (c f s : ℕ) (Ms Md : Hist) (j' : ℕ) (h' : Hist),
        BL adj σ ν j' h' ∧ j ≤ j' ∧ s < f ∧
        stOf adj h' =
          St.q io ⟨some P, ws', some ((hix c f (R (ws'.length + 1) Ms)).image ν), cur'⟩ o t ∧
        cur'.length < ν (c + s) ∧ (∀ i, c ≤ i → i < c + s → ν i ≤ cur'.length) ∧
        ws'.length + 1 ∈ P ∧ ws'.length + 1 < P.sup id ∧
        Pas adj σ ν c0 c (P.sup id) ws' none [] Ms ∧
        PasW adj σ ν (c + f + R (ws'.length + 1) Ms + 1) j' ws'
          (ν (c + f + R (ws'.length + 1) Ms)) cur' Md := by
    intro j1 ws1 M1 h1 hj1 hlt hpas hl1 hs1 hp
    obtain ⟨ws', c, f, Ms, h', g1, g2, g3, g4, g5, g6, g7⟩ := solo_hdr bs R hlt hpas hl1 hs1 hp
    refine ⟨ws', [], c, f, 0, Ms, [], _, h', g1, by omega, by omega, g4, ?_, ?_, g5, g6, g7,
      PasW.init _ _ _⟩
    · simpa using su.pos c
    · intro i hi1 hi2
      omega
  cases hd with
  | none =>
    have hcur : cur = [] := inv.start rfl
    subst hcur
    have hlt : ws.length < P.sup id := by simpa using inv.lt
    have hp : ∃ p ∈ P, ws.length < p ∧ p < P.sup id := by
      rcases hpend with ⟨Q, hQ, -⟩ | hp
      · cases hQ
      · simpa using hp
    exact start le_rfl hlt inv.pas hl hs hp
  | some Q =>
    obtain ⟨c, f, s, Ms, Md, hs1, hsf, hQ, hcl, hwP, hM, hpasS, hpasW⟩ := inv.word Q rfl
    have hsup : Q.sup id = ν (c + f + R (ws.length + 1) Ms) := by
      rw [hQ]
      exact hix_sup hν c f _
    have hwlt : ws.length + 1 < P.sup id := by simpa using inv.lt
    by_cases hx : ∃ x ∈ Q, cur.length < x ∧ x < Q.sup id
    · have hsf' : s < f := by
        obtain ⟨x, hxQ, hx1, hx2⟩ := hx
        rw [hQ] at hxQ
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxQ
        rw [hcl] at hx1
        rw [hsup] at hx2
        have h1 := hν.lt_iff_lt.mp hx1
        have h2 := hν.lt_iff_lt.mp hx2
        rcases mem_hix.mp hi with h | h <;> omega
      refine ⟨ws, cur, c, f, s, Ms, Md, j, h, hl, le_rfl, hsf', by rw [← hQ]; exact hs, ?_, ?_,
        hwP, hwlt, hpasS, hpasW⟩
      · rw [hcl]
        exact hν (by omega)
      · intro i _ hi2
        rw [hcl]
        exact hν.monotone (by omega)
    · have hp : ∃ p ∈ P, ws.length + 1 < p ∧ p < P.sup id := by
        rcases hpend with ⟨Q', hQ', hx'⟩ | hp
        · cases hQ'
          exact absurd hx' hx
        · simpa using hp
      have hcm : cur.length < Q.sup id := inv.cur_lt hν
      have hQall : ∀ y ∈ Q, y ≤ cur.length ∨ y = Q.sup id := by
        intro y hy
        by_contra hcon
        push Not at hcon
        have hle : y ≤ Q.sup id := Finset.le_sup (f := id) hy
        exact hx ⟨y, hy, hcon.1, by omega⟩
      obtain ⟨hl1, hs1'⟩ := run_to_end su hl hs hcm hQall (by omega)
      have hpas1 := inv.pas.endWord su hcm hwlt
      have hlen1 : (ws ++ [cur ++ dg ν j (Q.sup id - cur.length)]).length = ws.length + 1 := by
        simp
      exact start (by omega) (by rw [hlen1]; exact hwlt) hpas1 hl1 hs1'
        (by rw [hlen1]; exact hp)

/-- The junction of the second tree: its next mark with respect to the first tree is its
first mark with respect to the third tree. -/
theorem t2_junction (bs : BSetup adj σ ν) {d c2 D : ℕ} (hd : 1 ≤ d) (h0 : 1 + 2 * d = σ [])
    (R2 : ℕ → Hist → ℕ) (hR2 : ∀ i Ms, R2 (ν (c2 + i * d)) Ms = σ (base23 ν d c2 D i ++ Ms))
    {j : ℕ} {ws : List (List ℕ)} {hd2 : Option (Finset ℕ)} {cur : List ℕ} {M : Hist}
    (inv : SoloInv adj σ ν R2 (c2 + D * d + 1) ((t2ix c2 d D).image ν) j ws hd2 cur M)
    {h : Hist} (hl : BL adj σ ν j h) {o : TS} (hor : o.root ≠ none)
    (hs : stOf adj h = St.q true ⟨some ((t2ix c2 d D).image ν), ws, hd2, cur⟩ o true)
    (hne : ¬ TS.exh ⟨some ((t2ix c2 d D).image ν), ws, hd2, cur⟩) :
    ∃ (i c f s Rv : ℕ) (ws' : List (List ℕ)) (cur' : List ℕ) (j' : ℕ) (g12 g23 : Hist),
      i < D ∧ s < f ∧ BL adj σ ν j' g12 ∧ BL adj σ ν j' g23 ∧ j ≤ j' ∧
      ws'.length + 1 = ν (c2 + i * d) ∧ cur'.length = ν (c + s) ∧ ¬ o.exh ∧
      stOf adj g12 = St.q true o
        ⟨some ((t2ix c2 d D).image ν), ws', some ((hix c f Rv).image ν), cur'⟩ false ∧
      stOf adj g23 = St.q true {}
        ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)), ws',
          some ((jix c f s Rv).image ν), cur'⟩ true := by
  have su := bs.su
  have hν := su.mono
  obtain ⟨ws', cur', c, f, s, Ms, Md, j1, h1, hl1, hj1, hsf, hs1, hcl, hprev, hwP, hwlt, hpasS,
    hpasW⟩ := solo_prep bs R2 inv hl hs (pend_of_not_exh hne)
  rw [t2ix_sup hν hd] at hwlt hpasS
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hwP
  rcases mem_t2ix.mp hx with ⟨i, hi, rfl⟩ | rfl
  swap
  · omega
  obtain ⟨Rv, hRvdef⟩ : ∃ Rv, R2 (ws'.length + 1) Ms = Rv := ⟨_, rfl⟩
  rw [hRvdef] at hs1 hpasW
  have hRv : Rv = σ (base23 ν d c2 D i ++ Ms) := by
    rw [← hRvdef, ← hxe]
    exact hR2 i Ms
  have hmul := lt_mul_of (d := d) hi
  obtain ⟨hlb, hsb⟩ := base23_spec bs (c2 := c2) hd h0 hi
  have hsupc : (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)).sup id = ν (c2 + D * d) :=
    rset_sup hν (by omega)
  obtain ⟨hlc, hsc⟩ := hpasS (base23 ν d c2 D i) true _ {} false hlb hsb hsupc
    (by
      intro p hp hle
      simp only [wix_none] at hle
      obtain ⟨i', hi', rfl⟩ := mem_rset.mp hp
      have : ν (c2 + i * d) ≤ ν i' := hν.monotone (by omega)
      omega)
  have hg : ws'.length + 1 ∈ rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d) ∧
      ws'.length + 1 < (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)).sup id :=
    ⟨mem_rset.mpr ⟨c2 + i * d, Or.inl ⟨le_rfl, by omega⟩, hxe⟩, by rw [hsupc]; exact hwlt⟩
  have hIj : ∀ i' ∈ jix c f s Rv, c ≤ i' ∧ i' < c + f + Rv + 1 := by
    intro i' hi'
    rcases mem_jix.mp hi' with h | h | h <;> omega
  obtain ⟨hl23, hs23⟩ := step_gHdr su hlc hsc hg (a := Rv) (Set.mem_singleton_iff.mpr hRv)
    (jix c f s Rv) (jix_card hsf) hIj (j' := c + f + Rv + 1) (by omega)
  have hlt : ν (c + s) < ν (c + f + Rv) := hν (by omega)
  obtain ⟨hl23', hs23'⟩ := hpasW _ true _ _ {} false hl23 hs23 (jix_sup hν hsf)
    (by
      intro y hy
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hy
      have : ν (c + s) ≤ ν i' := hν.monotone (by rcases mem_jix.mp hi' with h | h | h <;> omega)
      omega)
  obtain ⟨hl12a, hs12a⟩ := run_to_mark su hl1 hs1 (ν (c + s))
    (Finset.mem_image.mpr ⟨c + s, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) hcl
    (by rw [hix_sup hν]; exact hlt)
    (by
      intro y hy
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hy
      by_cases hlt' : i' < c + s
      · left
        refine hprev i' ?_ hlt'
        rcases mem_hix.mp hi' with h | h <;> omega
      · right
        exact hν.monotone (by omega))
  obtain ⟨hl23a, hs23a⟩ := run_to_mark su hl23' hs23' (ν (c + s))
    (Finset.mem_image.mpr ⟨c + s, mem_jix.mpr (Or.inl rfl), rfl⟩) hcl
    (by rw [jix_sup hν hsf]; exact hlt)
    (by
      intro y hy
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hy
      right
      exact hν.monotone (by rcases mem_jix.mp hi' with h | h | h <;> omega))
  obtain ⟨hchk, hs12b⟩ := mark_okS bs hl12a hs12a hor
  rw [checkQ_in_S] at hchk
  have hs23b : stOf adj (base23 ν d c2 D i ++ Ms ++ [Sum.inl Rv] ++
      [Sum.inr ((jix c f s Rv).image ν)] ++ Md ++ digs ν j1 (ν (c + s) - cur'.length)) =
      St.q true {} ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)), ws',
        some ((jix c f s Rv).image ν), cur' ++ dg ν j1 (ν (c + s) - cur'.length)⟩ true :=
    (mark_ok bs hl23a hs23a).2.2
  refine ⟨i, c, f, s, Rv, ws', _, _, _, _, hi, hsf, hl12a, hl23a, by omega, hxe.symm, ?_, hchk,
    hs12b, hs23b⟩
  rw [List.length_append, dg_length]
  omega

end Junction

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The root indices of the first tree with respect to the second tree. -/
def t1ix (d : ℕ) : Finset ℕ := (Finset.Ico 0 (d - 1) ∪ {2 * d - 2}) ∪ {2 * d - 1}

theorem mem_t1ix {d x : ℕ} : x ∈ t1ix d ↔ x < d - 1 ∨ x = 2 * d - 2 ∨ x = 2 * d - 1 := by
  simp only [t1ix, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Nat.zero_le, true_and,
    or_assoc]

theorem t1ix_card {d : ℕ} (hd : 2 ≤ d) : (t1ix d).card = d + 1 := by
  unfold t1ix
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_Ico.mp h
      omega
    · have := Finset.mem_singleton.mp h
      omega)), Finset.card_singleton,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
      have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem t1ix_sup {ν : ℕ → ℕ} (hν : StrictMono ν) {d : ℕ} (hd : 2 ≤ d) :
    ((t1ix d).image ν).sup id = ν (2 * d - 1) :=
  sup_image_top hν _ _ (fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · have := Finset.mem_Ico.mp h
      omega
    · have := Finset.mem_singleton.mp h
      omega)

/-- The header indices of the last split word of the first tree in its game with the third
tree: `u` marks, then the `k`-th mark of the other game. -/
def b13 (c u e k : ℕ) : Finset ℕ := (Finset.Ico c (c + u) ∪ {c + u + k - 1}) ∪ {c + u + e}

theorem mem_b13 {c u e k i : ℕ} :
    i ∈ b13 c u e k ↔ (c ≤ i ∧ i < c + u) ∨ i = c + u + k - 1 ∨ i = c + u + e := by
  simp only [b13, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, or_assoc]

theorem b13_card {c u e k : ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) : (b13 c u e k).card = u + 2 := by
  unfold b13
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_Ico.mp h
      omega
    · have := Finset.mem_singleton.mp h
      omega)), Finset.card_singleton,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (fun h => by
      have := Finset.mem_Ico.mp h
      omega)), Finset.card_singleton, Nat.card_Ico]
  omega

theorem b13_sup {ν : ℕ → ℕ} (hν : StrictMono ν) {c u e k : ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) :
    ((b13 c u e k).image ν).sup id = ν (c + u + e) :=
  sup_image_top hν _ _ (fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · have := Finset.mem_Ico.mp h
      omega
    · have := Finset.mem_singleton.mp h
      omega)

section LastWord

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The first tree creates its last split word, which is a split word of both games. -/
theorem t1_makeB (bs : BSetup adj σ ν) (v : TV) (hreg : v.Reg) (pB K : ℕ) (hK : 1 ≤ K)
    (hpA : pB ∈ v.PA) (hpB : pB ∈ v.PB) (hplt : pB < v.PA.sup id) (hw : v.w0 < pB)
    (hnoA : ∀ QA QB, v.hd = some (QA, QB) → ∀ x ∈ QA, x ≤ v.cur.length ∨ x = QA.sup id)
    (hnoP : ∀ p ∈ v.PA, p ≤ v.w0 ∨ pB ≤ p)
    {j : ℕ} {gA gB : Hist} (hlA : BL adj σ ν j gA) (hlB : BL adj σ ν j gB) {io : Bool}
    {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj gA = St.q io v.A oA tA) (hsB : stOf adj gB = St.q io v.B oB tB) :
    ∃ (ws' : List (List ℕ)) (c u e : ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧
      BL adj σ ν j' gB' ∧ j ≤ j' ∧ 1 ≤ e ∧ ws'.length + 1 = pB ∧
      stOf adj gA' =
        St.q io ⟨some v.PA, ws', some ((b13 c u e (min K e)).image ν), []⟩ oA tA ∧
      stOf adj gB' = St.q io ⟨some v.PB, ws', some ((hix (c + u) e 0).image ν), []⟩ oB tB := by
  have su := bs.su
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  have hneq : PA.sup id = PB.sup id := hreg.n_eq
  have hpA' : pB ∈ PA := hpA
  have hpB' : pB ∈ PB := hpB
  have hplt' : pB < PA.sup id := hplt
  have start : ∀ {j1 : ℕ} {ws1 : List (List ℕ)} {g1A g1B : Hist}, j ≤ j1 → ws1.length < pB →
      (∀ p ∈ PA, p ≤ ws1.length ∨ pB ≤ p) → (∀ y ∈ PB, y ≤ ws1.length ∨ pB ≤ y) →
      BL adj σ ν j1 g1A → BL adj σ ν j1 g1B →
      stOf adj g1A = St.q io ⟨some PA, ws1, none, []⟩ oA tA →
      stOf adj g1B = St.q io ⟨some PB, ws1, none, []⟩ oB tB →
      ∃ (ws' : List (List ℕ)) (c u e : ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧
        BL adj σ ν j' gB' ∧ j ≤ j' ∧ 1 ≤ e ∧ ws'.length + 1 = pB ∧
        stOf adj gA' =
          St.q io ⟨some PA, ws', some ((b13 c u e (min K e)).image ν), []⟩ oA tA ∧
        stOf adj gB' = St.q io ⟨some PB, ws', some ((hix (c + u) e 0).image ν), []⟩ oB tB := by
    intro j1 ws1 g1A g1B hj1 hlt1 hPA1 hPB1 hl1A hl1B hs1A hs1B
    obtain ⟨hl2A, hs2A⟩ := fill_run su (pB - ws1.length - 1) hl1A hs1A
      (by
        intro i hi1 hi2 hi
        rcases hPA1 i hi with h | h <;> omega)
      (by omega)
    obtain ⟨hl2B, hs2B⟩ := fill_run su (pB - ws1.length - 1) hl1B hs1B
      (by
        intro i hi1 hi2 hi
        rcases hPB1 i hi with h | h <;> omega)
      (by rw [← hneq]; omega)
    have hlen2 : (ws1 ++ fillWords ν j1 (pB - ws1.length - 1)).length + 1 = pB := by
      simp only [List.length_append, fillWords_length]
      omega
    have hjc := le_fillEnd ν j1 (pB - ws1.length - 1)
    generalize fillEnd ν j1 (pB - ws1.length - 1) = c at hl2A hl2B hjc
    generalize g1A ++ fillMoves ν j1 (pB - ws1.length - 1) = g2A at hl2A hs2A
    generalize g1B ++ fillMoves ν j1 (pB - ws1.length - 1) = g2B at hl2B hs2B
    generalize ws1 ++ fillWords ν j1 (pB - ws1.length - 1) = ws2 at hs2A hs2B hlen2
    obtain ⟨u, hue⟩ : ∃ u, σ g2A = u := ⟨_, rfl⟩
    obtain ⟨a12, ha12⟩ : ∃ a, σ g2B = a := ⟨_, rfl⟩
    obtain ⟨k, hk, hk1, hke⟩ : ∃ k, k = min K (a12 + 1) ∧ 1 ≤ k ∧ k ≤ a12 + 1 :=
      ⟨_, rfl, le_min hK (by omega), min_le_right _ _⟩
    obtain ⟨hl3A, hs3A⟩ := step_gHdr su hl2A hs2A
      ⟨by rw [hlen2]; exact hpA', by rw [hlen2]; exact hplt'⟩
      (a := u) (Set.mem_singleton_iff.mpr hue.symm) (b13 c u (a12 + 1) k) (b13_card hk1 hke)
      (by
        intro i hi
        rcases mem_b13.mp hi with h | h | h <;> omega)
      (j' := c + u + (a12 + 1) + 1) (by omega)
    obtain ⟨hl3B, hs3B⟩ := step_gHdr su hl2B hs2B
      ⟨by rw [hlen2]; exact hpB', by rw [hlen2, ← hneq]; exact hplt'⟩
      (a := a12) (Set.mem_singleton_iff.mpr ha12.symm) (hix (c + u) (a12 + 1) 0)
      (hix_card _ _ _)
      (by
        intro i hi
        rcases mem_hix.mp hi with h | h <;> omega)
      (j' := c + u + (a12 + 1) + 1) (by omega)
    subst hk
    exact ⟨ws2, c, u, a12 + 1, _, _, _, hl3A, hl3B, by omega, by omega, hlen2, hs3A, hs3B⟩
  cases hd with
  | none =>
    have hcur : cur = [] := hreg.start rfl
    subst hcur
    have hw' : ws.length < pB := by simpa [TV.w0] using hw
    refine start le_rfl hw' ?_ ?_ hlA hlB hsA hsB
    · intro p hp
      have := hnoP p hp
      simpa [TV.w0] using this
    · intro y hy
      have := hreg.root_ord y hy
      simp only [TV.w0] at this
      rcases this with h | h | h
      · left; simpa using h
      · right
        have h' : y = PB.sup id := h
        omega
      · exact Or.inr (h pB hpA' hplt')
  | some QQ =>
    obtain ⟨QA, QB⟩ := QQ
    obtain ⟨hm, hcm, hwn⟩ : QA.sup id = QB.sup id ∧ cur.length < QA.sup id ∧
        ws.length + 1 < PA.sup id := hreg.inword QA QB rfl
    have hw' : ws.length + 1 < pB := by simpa [TV.w0] using hw
    have hAno : ∀ y ∈ QA, y ≤ cur.length ∨ y = QA.sup id := hnoA QA QB rfl
    have hBno : ∀ y ∈ QB, y ≤ cur.length ∨ y = QB.sup id := by
      intro y hy
      by_contra hcon
      push Not at hcon
      have hle : y ≤ QB.sup id := Finset.le_sup (f := id) hy
      have := hreg.last QA QB rfl ⟨y, hy, hcon.1, by omega⟩ pB hpA'
      rcases this with h | h
      · have h' : pB ≤ ws.length + 1 := h
        omega
      · have h' : pB = PA.sup id := h
        omega
    have hsA' : stOf adj gA = St.q io ⟨some PA, ws, some QA, cur⟩ oA tA := hsA
    have hsB' : stOf adj gB = St.q io ⟨some PB, ws, some QB, cur⟩ oB tB := hsB
    obtain ⟨hlA1, hsA1⟩ := run_to_end su hlA hsA' hcm hAno (by omega)
    obtain ⟨hlB1, hsB1⟩ := run_to_end su hlB hsB' (by rw [← hm]; exact hcm) hBno
      (by rw [← hneq]; omega)
    rw [← hm] at hlB1 hsB1
    have hlen1 : (ws ++ [cur ++ dg ν j (QA.sup id - cur.length)]).length = ws.length + 1 := by
      simp
    refine start (by omega) (by rw [hlen1]; exact hw') ?_ ?_ hlA1 hlB1 hsA1 hsB1
    · intro p hp
      rw [hlen1]
      have := hnoP p hp
      simpa [TV.w0] using this
    · intro y hy
      rw [hlen1]
      have := hreg.root_ord y hy
      simp only [TV.w0] at this
      rcases this with h | h | h
      · left; simpa using h
      · right
        have h' : y = PB.sup id := h
        omega
      · exact Or.inr (h pB hpA' hplt')

/-- The first tree is inside its last split word and has passed its first `s3` marks. -/
def InB (ν : ℕ → ℕ) (pB K : ℕ) (v : TV) (c u e s3 : ℕ) : Prop :=
  1 ≤ e ∧ s3 ≤ u ∧ v.ws.length + 1 = pB ∧
    v.hd = some ((b13 c u e (min K e)).image ν, (hix (c + u) e 0).image ν) ∧
    (∀ i, c ≤ i → i < c + s3 → ν i ≤ v.cur.length) ∧ v.cur.length < ν (c + s3)

/-- The static facts about the root chunks of the first tree. -/
structure T1root (pB : ℕ) (P13 P12 : Finset ℕ) : Prop where
  memA : pB ∈ P13
  memB : pB ∈ P12
  lt : pB < P13.sup id
  maxA : ∀ p ∈ P13, p ≤ pB ∨ p = P13.sup id

/-- The first tree is either before or inside its last split word. -/
def T1mode (ν : ℕ → ℕ) (pB K : ℕ) (v : TV) : Prop :=
  (v.Reg ∧ v.w0 < pB) ∨ ∃ c u e s3, InB ν pB K v c u e s3

theorem InB.not_exh (hν : StrictMono ν) {pB K : ℕ} (hK : 1 ≤ K) {v : TV} {c u e s3 : ℕ}
    (hin : InB ν pB K v c u e s3) : ¬ v.A.exh := by
  obtain ⟨he, hsu, -, hhd, -, hcl⟩ := hin
  obtain ⟨k, hk, hk1, hke⟩ : ∃ k, k = min K e ∧ 1 ≤ k ∧ k ≤ e :=
    ⟨_, rfl, le_min hK he, min_le_right _ _⟩
  rw [← hk] at hhd
  intro hex
  rw [TV.A_exh_iff] at hex
  have hmem : ν (c + u + k - 1) ∈ (b13 c u e k).image ν :=
    Finset.mem_image.mpr ⟨_, mem_b13.mpr (Or.inr (Or.inl rfl)), rfl⟩
  have h1 : ν (c + s3) ≤ ν (c + u + k - 1) := hν.monotone (by omega)
  rcases hex.2 _ _ hhd _ hmem with h | h
  · omega
  · rw [b13_sup hν hk1 hke] at h
    have := hν.injective h
    omega

/-- Inside the last split word, the first tree makes a mark of the game with the third
tree only. -/
theorem t1_mark3 (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {v : TV} {c u e s3 : ℕ}
    (hin : InB ν pB K v c u e s3) (hs3 : s3 < u) {j : ℕ} {gA gB : Hist}
    (hlA : BL adj σ ν j gA) (hlB : BL adj σ ν j gB) {io : Bool} {oA oB : TS} {tA tB : Bool}
    (hsA : stOf adj gA = St.q io v.A oA tA) (hsB : stOf adj gB = St.q io v.B oB tB) :
    ∃ (v' : TV) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧ j ≤ j' ∧
      InB ν pB K v' c u e (s3 + 1) ∧ v'.PA = v.PA ∧ v'.PB = v.PB ∧
      stOf adj gA' = (St.q io v'.A oA tA).afterMark ∧ stOf adj gB' = St.q io v'.B oB tB := by
  have hν := bs.su.mono
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  obtain ⟨he, hsu, hws, hhd, hprev, hcl⟩ := hin
  have hhd' : hd = some ((b13 c u e (min K e)).image ν, (hix (c + u) e 0).image ν) := hhd
  subst hhd'
  obtain ⟨k, hk, hk1, hke⟩ : ∃ k, k = min K e ∧ 1 ≤ k ∧ k ≤ e :=
    ⟨_, rfl, le_min hK he, min_le_right _ _⟩
  have hsA' : stOf adj gA = St.q io ⟨some PA, ws, some ((b13 c u e k).image ν), cur⟩ oA tA := by
    rw [hk]
    exact hsA
  have hsB' : stOf adj gB = St.q io ⟨some PB, ws, some ((hix (c + u) e 0).image ν), cur⟩ oB tB :=
    hsB
  have hsupA : ((b13 c u e k).image ν).sup id = ν (c + u + e) := b13_sup hν hk1 hke
  have hsupB : ((hix (c + u) e 0).image ν).sup id = ν (c + u + e + 0) := hix_sup hν _ _ _
  have hprev' : ∀ i, c ≤ i → i < c + s3 → ν i ≤ cur.length := hprev
  have hcl' : cur.length < ν (c + s3) := hcl
  obtain ⟨cur', j', gA', gB', hlA', hlB', hlen, hj, hsA1, hsB1⟩ := adv_in bs
    (by rw [hsupA, hsupB]; rfl) (ν (c + s3))
    (Finset.mem_image.mpr ⟨c + s3, mem_b13.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) hcl'
    (by rw [hsupA]; exact hν (by omega))
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      by_cases hlt : i < c + s3
      · left
        refine hprev' i ?_ hlt
        rcases mem_b13.mp hi with h | h | h <;> omega
      · right
        exact hν.monotone (by omega))
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      right
      exact hν.monotone (by rcases mem_hix.mp hi with h | h <;> omega))
    hlA hlB hsA' hsB'
  have hnot : ν (c + s3) ∉ (hix (c + u) e 0).image ν := by
    intro hmem
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hmem
    have := hν.injective hie
    rcases mem_hix.mp hi with h | h <;> omega
  rw [ite_eq_right hnot] at hsB1
  refine ⟨⟨PA, PB, ws, some ((b13 c u e (min K e)).image ν, (hix (c + u) e 0).image ν), cur'⟩,
    j', gA', gB', hlA', hlB', hj, ⟨he, by omega, hws, rfl, ?_, ?_⟩, rfl, rfl, ?_, hsB1⟩
  · intro i _ hi2
    change ν i ≤ cur'.length
    rw [hlen]
    exact hν.monotone (by omega)
  · change cur'.length < ν (c + (s3 + 1))
    rw [hlen]
    exact hν (by omega)
  · rw [← hk]
    exact hsA1

/-- If the first tree has only its last mark left in the game with the third tree, then the
third tree has no further marks. -/
theorem t1_hyp (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {v : TV} {c u e : ℕ}
    (hin : InB ν pB K v c u e u) (hroot : ∀ p ∈ v.PA, p ≤ pB ∨ p = v.PA.sup id) {j : ℕ}
    {gA : Hist} (hlA : BL adj σ ν j gA) {oA : TS} (hor : oA.root ≠ none) (hne : ¬ oA.exh)
    (hsA : stOf adj gA = St.q true v.A oA false) : False := by
  have su := bs.su
  have hν := su.mono
  obtain ⟨PA, PB, ws, hd, cur⟩ := v
  obtain ⟨he, hsu, hws, hhd, hprev, hcl⟩ := hin
  have hhd' : hd = some ((b13 c u e (min K e)).image ν, (hix (c + u) e 0).image ν) := hhd
  subst hhd'
  obtain ⟨k, hk, hk1, hke⟩ : ∃ k, k = min K e ∧ 1 ≤ k ∧ k ≤ e :=
    ⟨_, rfl, le_min hK he, min_le_right _ _⟩
  have hsA' : stOf adj gA = St.q true ⟨some PA, ws, some ((b13 c u e k).image ν), cur⟩ oA false :=
    by
    rw [hk]
    exact hsA
  have hsupA : ((b13 c u e k).image ν).sup id = ν (c + u + e) := b13_sup hν hk1 hke
  have hprev' : ∀ i, c ≤ i → i < c + u → ν i ≤ cur.length := hprev
  have hcl' : cur.length < ν (c + u) := hcl
  have hws' : ws.length + 1 = pB := hws
  have hroot' : ∀ p ∈ PA, p ≤ pB ∨ p = PA.sup id := hroot
  have h1 : ν (c + u) ≤ ν (c + u + k - 1) := hν.monotone (by omega)
  obtain ⟨hl1, hs1⟩ := run_to_mark su hlA hsA' (ν (c + u + k - 1))
    (Finset.mem_image.mpr ⟨_, mem_b13.mpr (Or.inr (Or.inl rfl)), rfl⟩) (by omega)
    (by rw [hsupA]; exact hν (by omega))
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rcases mem_b13.mp hi with h | h | h
      · exact Or.inl (hprev' i h.1 h.2)
      · right
        rw [h]
      · right
        exact hν.monotone (by omega))
  obtain ⟨hchk, -⟩ := mark_okF bs hl1 hs1 hor
  rw [checkQ_in_F] at hchk
  apply hne
  apply hchk.mp
  rw [TS.exh_mk', hsupA, List.length_append, dg_length]
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [hws']
    exact hroot' p hp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    rcases mem_b13.mp hi with h | h | h
    · left
      have : ν i ≤ ν (c + u + k - 1) := hν.monotone (by omega)
      omega
    · left
      rw [h]
      omega
    · right
      rw [h]

/-- One step of the first tree in its game with the third tree, or the state in which only
its last mark is left. -/
theorem t1_core (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {P13 P12 : Finset ℕ}
    (hr : T1root pB P13 P12) {v : TV} (hPA : v.PA = P13) (hPB : v.PB = P12)
    (hmode : T1mode ν pB K v) {j : ℕ} {gA gB : Hist} (hlA : BL adj σ ν j gA)
    (hlB : BL adj σ ν j gB) {oA oB : TS} {tB : Bool}
    (hsA : stOf adj gA = St.q true v.A oA false) (hsB : stOf adj gB = St.q true v.B oB tB) :
    (∃ (v' : TV) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧ j ≤ j' ∧
      T1mode ν pB K v' ∧ v'.PA = P13 ∧ v'.PB = P12 ∧ ¬ v'.A.exh ∧
      stOf adj gA' = (St.q true v'.A oA false).afterMark ∧
      stOf adj gB' = St.q true v'.B oB tB) ∨
    (∃ (v' : TV) (c u e : ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧
      j ≤ j' ∧ InB ν pB K v' c u e u ∧ v'.PA = P13 ∧ v'.PB = P12 ∧
      stOf adj gA' = St.q true v'.A oA false ∧ stOf adj gB' = St.q true v'.B oB tB) := by
  have su := bs.su
  have hν := su.mono
  -- inside the last word
  have inB : ∀ {v1 : TV} {c u e s3 : ℕ} {j1 : ℕ} {g1A g1B : Hist}, j ≤ j1 → v1.PA = P13 →
      v1.PB = P12 → InB ν pB K v1 c u e s3 → BL adj σ ν j1 g1A → BL adj σ ν j1 g1B →
      stOf adj g1A = St.q true v1.A oA false → stOf adj g1B = St.q true v1.B oB tB →
      (∃ (v' : TV) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧ j ≤ j' ∧
        T1mode ν pB K v' ∧ v'.PA = P13 ∧ v'.PB = P12 ∧ ¬ v'.A.exh ∧
        stOf adj gA' = (St.q true v'.A oA false).afterMark ∧
        stOf adj gB' = St.q true v'.B oB tB) ∨
      (∃ (v' : TV) (c u e : ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧
        BL adj σ ν j' gB' ∧ j ≤ j' ∧ InB ν pB K v' c u e u ∧ v'.PA = P13 ∧ v'.PB = P12 ∧
        stOf adj gA' = St.q true v'.A oA false ∧ stOf adj gB' = St.q true v'.B oB tB) := by
    intro v1 c u e s3 j1 g1A g1B hj1 hPA1 hPB1 hin hl1A hl1B hs1A hs1B
    by_cases hs3 : s3 < u
    · left
      obtain ⟨v', j', gA', gB', k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
        t1_mark3 bs hK hin hs3 hl1A hl1B hs1A hs1B
      exact ⟨v', j', gA', gB', k1, k2, by omega, Or.inr ⟨c, u, e, s3 + 1, k4⟩, k5.trans hPA1,
        k6.trans hPB1, k4.not_exh hν hK, k7, k8⟩
    · right
      have hsu : s3 = u := by
        have := hin.2.1
        omega
      subst hsu
      exact ⟨v1, c, s3, e, j1, g1A, g1B, hl1A, hl1B, hj1, hin, hPA1, hPB1, hs1A, hs1B⟩
  rcases hmode with ⟨hreg, hw⟩ | ⟨c, u, e, s3, hin⟩
  · have hpBA : pB ∈ v.PA := by rw [hPA]; exact hr.memA
    have hpBlt : pB < v.PA.sup id := by rw [hPA]; exact hr.lt
    by_cases below : (∃ QA QB, v.hd = some (QA, QB) ∧ ∃ x ∈ QA, v.cur.length < x ∧ x < QA.sup id) ∨
        (∃ p ∈ v.PA, v.w0 < p ∧ p < pB)
    · left
      have hne1 : ¬ v.A.exh := by
        rw [TV.A_exh_iff]
        intro h
        rcases h.1 pB hpBA with h1 | h1 <;> omega
      obtain ⟨v', j', gA', gB', hlA', hlB', hreg', k', hd', -, hsA', hdis, hskip, -, -, hj,
        hstay⟩ := advK bs v hreg hne1 hlA hlB hsA hsB
      have hw' : v'.w0 < pB := by
        rcases below with hb | ⟨p, hp, hp1, hp2⟩
        · rw [hstay hb]
          exact hw
        · exact lt_of_le_of_lt (hskip p hp hp1 (by omega)) hp2
      have hne' : ¬ v'.A.exh := by
        rw [TV.A_exh_iff]
        intro h
        rcases h.1 pB (by rw [k'.pa]; exact hpBA) with h1 | h1
        · omega
        · rw [k'.pa] at h1
          omega
      have hsB' : stOf adj gB' = St.q true v'.B oB tB := by
        rcases hdis with ⟨h, -⟩ | h
        · exact absurd h hne'
        · exact h
      exact ⟨v', j', gA', gB', hlA', hlB', hj, Or.inl ⟨hreg', hw'⟩, k'.pa.trans hPA,
        k'.pb.trans hPB, hne', hsA', hsB'⟩
    · push Not at below
      obtain ⟨hb1, hb2⟩ := below
      obtain ⟨ws', c, u, e, j1, gA1, gB1, hlA1, hlB1, hj1, he, hws, hsA1, hsB1⟩ :=
        t1_makeB bs v hreg pB K hK hpBA (by rw [hPB]; exact hr.memB) hpBlt hw
          (by
            intro QA QB hQ x hx
            by_cases hc : v.cur.length < x
            · right
              have hle : x ≤ QA.sup id := Finset.le_sup (f := id) hx
              have := hb1 QA QB hQ x hx hc
              omega
            · left
              omega)
          (by
            intro p hp
            by_cases hc : v.w0 < p
            · exact Or.inr (hb2 p hp hc)
            · left
              omega)
          hlA hlB hsA hsB
      exact inB (v1 := ⟨v.PA, v.PB, ws', some ((b13 c u e (min K e)).image ν,
        (hix (c + u) e 0).image ν), []⟩) hj1 hPA hPB
        ⟨he, Nat.zero_le _, hws, rfl, fun i h1 h2 => by omega, by simpa using su.pos c⟩
        hlA1 hlB1 hsA1 hsB1
  · exact inB le_rfl hPA hPB hin hlA hlB hsA hsB

/-- One step of the first tree in its game with the third tree, while the third tree still
has marks. -/
theorem t1_step13 (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {P13 P12 : Finset ℕ}
    (hr : T1root pB P13 P12) {v : TV} (hPA : v.PA = P13) (hPB : v.PB = P12)
    (hmode : T1mode ν pB K v) {j : ℕ} {gA gB : Hist} (hlA : BL adj σ ν j gA)
    (hlB : BL adj σ ν j gB) {oA oB : TS} {tB : Bool} (hor : oA.root ≠ none) (hne : ¬ oA.exh)
    (hsA : stOf adj gA = St.q true v.A oA false) (hsB : stOf adj gB = St.q true v.B oB tB) :
    ∃ (v' : TV) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧ j ≤ j' ∧
      T1mode ν pB K v' ∧ v'.PA = P13 ∧ v'.PB = P12 ∧ ¬ v'.A.exh ∧
      stOf adj gA' = (St.q true v'.A oA false).afterMark ∧
      stOf adj gB' = St.q true v'.B oB tB := by
  rcases t1_core bs hK hr hPA hPB hmode hlA hlB hsA hsB with h | h
  · exact h
  · obtain ⟨v', c, u, e, j', gA', gB', k1, k2, k3, k4, k5, k6, k7, k8⟩ := h
    exact (t1_hyp bs hK k4 (by rw [k5]; exact hr.maxA) k1 hor hne k7).elim

/-- When the third tree has no further marks, the first tree has only its last mark left. -/
theorem t1_finish13 (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {P13 P12 : Finset ℕ}
    (hr : T1root pB P13 P12) {v : TV} (hPA : v.PA = P13) (hPB : v.PB = P12)
    (hmode : T1mode ν pB K v) {j : ℕ} {gA gB : Hist} (hlA : BL adj σ ν j gA)
    (hlB : BL adj σ ν j gB) {oA oB : TS} {tB : Bool} (hor : oA.root ≠ none) (hex : oA.exh)
    (hsA : stOf adj gA = St.q true v.A oA false) (hsB : stOf adj gB = St.q true v.B oB tB) :
    ∃ (v' : TV) (c u e : ℕ) (j' : ℕ) (gA' gB' : Hist), BL adj σ ν j' gA' ∧ BL adj σ ν j' gB' ∧
      j ≤ j' ∧ InB ν pB K v' c u e u ∧ v'.PA = P13 ∧ v'.PB = P12 ∧
      stOf adj gA' = St.q true v'.A oA false ∧ stOf adj gB' = St.q true v'.B oB tB := by
  rcases t1_core bs hK hr hPA hPB hmode hlA hlB hsA hsB with h | h
  · obtain ⟨v', j', gA', gB', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
    obtain ⟨hchk, -⟩ := mark_okF bs k1 k8 hor
    rw [checkQ_in_F] at hchk
    exact absurd (hchk.mpr hex) k7
  · exact h

/-- The game of the first and the third tree, up to the last mark of the third tree. -/
theorem loopB2 (bs : BSetup adj σ ν) {pB K : ℕ} (hK : 1 ≤ K) {P13 P12 : Finset ℕ}
    (hr : T1root pB P13 P12) (m : ℕ ×ₗ ℕ) : ∀ (v1 v3 : TV), v3.mu = m → v1.PA = P13 →
    v1.PB = P12 → T1mode ν pB K v1 → v3.Reg → v3.Junc → Mrg v3.PA v3.PB → ¬ v3.A.exh →
    ¬ v1.A.exh → ∀ {j : ℕ} {g13 g12 g23 : Hist} {o12 o23 : TS} {t12 t23 : Bool},
    BL adj σ ν j g13 → BL adj σ ν j g12 → BL adj σ ν j g23 →
    stOf adj g13 = St.q true v3.A v1.A true → stOf adj g12 = St.q true v1.B o12 t12 →
    stOf adj g23 = St.q true v3.B o23 t23 →
    ∃ (v1' v3' : TV) (j' : ℕ) (g13' g12' g23' : Hist), BL adj σ ν j' g13' ∧
      BL adj σ ν j' g12' ∧ BL adj σ ν j' g23' ∧ j ≤ j' ∧ v1'.PA = P13 ∧ v1'.PB = P12 ∧
      T1mode ν pB K v1' ∧ ¬ v1'.A.exh ∧ v3'.Reg ∧ v3.Keep v3' ∧ v3'.hd ≠ none ∧ v3'.A.exh ∧
      stOf adj g13' = St.q true v1'.A v3'.A false ∧ stOf adj g12' = St.q true v1'.B o12 t12 ∧
      stOf adj g23' = (St.q true v3'.B o23 t23).afterMark := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  intro v1 v3 hm hPA hPB hmode reg3 junc3 mrg3 hne3 hne1 j g13 g12 g23 o12 o23 t12 t23 hl13 hl12
    hl23 hs13 hs12 hs23
  have su := bs.su
  obtain ⟨v3a, j1, g13a, g23a, hl13a, hl23a, reg3a, k3a, hd3a, hmu, hs13a, hdis, -, -, hjunc, hj1,
    -⟩ := advK bs v3 reg3 hne3 hl13 hl23 hs13 hs23
  obtain ⟨-, hs13a'⟩ := mark_okS bs hl13a hs13a (Option.some_ne_none _)
  by_cases hex : v3a.A.exh
  · exact ⟨v1, v3a, j1, g13a, g12, g23a, hl13a, hl12.mono' su hj1, hl23a, hj1, hPA, hPB, hmode,
      hne1, reg3a, k3a, hd3a, hex, hs13a', hs12, hjunc junc3 hex mrg3⟩
  · have hs23a : stOf adj g23a = St.q true v3a.B o23 t23 := by
      rcases hdis with ⟨h, -⟩ | h
      · exact absurd h hex
      · exact h
    obtain ⟨v1a, j2, g13b, g12b, hl13b, hl12b, hj2, hmode', hPA', hPB', hne1', hs13b, hs12b⟩ :=
      t1_step13 bs hK hr hPA hPB hmode hl13a (hl12.mono' su hj1) (Option.some_ne_none _) hex
        hs13a' hs12
    obtain ⟨-, hs13b'⟩ := mark_okF bs hl13b hs13b (Option.some_ne_none _)
    obtain ⟨v1', v3', j', g13', g12', g23', n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
      n14, n15⟩ := ih v3a.mu (by rw [← hm]; exact hmu) v1a v3a rfl hPA' hPB' hmode' reg3a
        (k3a.junc junc3) (by rw [k3a.pa, k3a.pb]; exact mrg3) hex hne1' hl13b hl12b
        (hl23a.mono' su hj2) hs13b' hs12b hs23a
    exact ⟨v1', v3', j', g13', g12', g23', n1, n2, n3, by omega, n5, n6, n7, n8, n9,
      k3a.trans n10, n11, n12, n13, n14, n15⟩

end LastWord

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- A tree whose second game has no pending marks in the current word is regular. -/
theorem reg_of_Bdone {PA PB : Finset ℕ} {ws : List (List ℕ)} {QA QB : Finset ℕ} {cur : List ℕ}
    (hn : PA.sup id = PB.sup id) (hm : QA.sup id = QB.sup id) (hcm : cur.length < QA.sup id)
    (hw : ws.length + 1 < PA.sup id)
    (hroot : ∀ y ∈ PB, y ≤ ws.length + 1 ∨ y = PB.sup id ∨ ∀ p ∈ PA, p < PA.sup id → p ≤ y)
    (hQ : ∀ y ∈ QB, y ≤ cur.length ∨ y = QB.sup id) :
    (TV.mk PA PB ws (some (QA, QB)) cur).Reg := by
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro QA' QB' he
    cases he
    exact ⟨hm, hcm, hw⟩
  · intro he
    cases he
  · intro y hy
    have := hroot y hy
    simpa [TV.w0] using this
  · intro QA' QB' he y hy
    cases he
    rcases hQ y hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro QA' QB' he hpend
    cases he
    obtain ⟨y, hy, h1, h2⟩ := hpend
    rcases hQ y hy with h | h
    · exact absurd h1 (not_lt.mpr h)
    · exact absurd h2 (by rw [h]; exact lt_irrefl _)
  · change ws.length < PA.sup id
    omega

/-- A tree whose second game has no pending marks in the current word and no later split
words in common with the first game has no pending position of both games. -/
theorem nob_of_Bdone {PA PB : Finset ℕ} {ws : List (List ℕ)} {QA QB : Finset ℕ} {cur : List ℕ}
    (hQ : ∀ y ∈ QB, y ≤ cur.length ∨ y = QB.sup id)
    (hroot : ∀ p ∈ PA, ws.length + 1 < p → p < PA.sup id → p ∉ PB) :
    (TV.mk PA PB ws (some (QA, QB)) cur).NoB := by
  refine ⟨?_, ?_⟩
  · intro QA' QB' he y hy h1 h2
    cases he
    rcases hQ y hy with h | h
    · exact absurd h1 (not_lt.mpr h)
    · exact absurd h2 (by rw [h]; exact lt_irrefl _)
  · intro p hp hwp hps
    exact hroot p hp (by simpa [TV.w0] using hwp) hps

section PhaseThree

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The game of the first two trees inside the last split word of the first tree and the
junction word of the second tree, up to the mark of the first tree that is its last mark
with respect to the third tree. -/
theorem loopB3 (bs : BSetup adj σ ν) {P13 P12 P2 P23 : Finset ℕ} {ws1 ws2 : List (List ℕ)}
    {c u e k c' f s Rv : ℕ} (hk1 : 1 ≤ k) (hke : k ≤ e) (hkf : k ≤ f - s)
    (hkmin : k = e ∨ k = f - s) (hsf : s < f)
    (hrootT1 : ∀ p ∈ P12, p ≤ ws1.length + 1 ∨ p = P12.sup id) {o13 o23 : TS} (n : ℕ) :
    ∀ (i : ℕ) {cur1 cur2 : List ℕ} {j : ℕ} {g12 g13 g23 : Hist}, i + n + 1 = k →
      cur1.length < ν (c + u + i) → (∀ x, c ≤ x → x < c + u + i → ν x ≤ cur1.length) →
      cur2.length = ν (c' + s + i) →
      BL adj σ ν j g12 → BL adj σ ν j g13 → BL adj σ ν j g23 →
      stOf adj g12 = St.q true ⟨some P12, ws1, some ((hix (c + u) e 0).image ν), cur1⟩
        ⟨some P2, ws2, some ((hix c' f Rv).image ν), cur2⟩ false →
      stOf adj g13 = St.q true ⟨some P13, ws1, some ((b13 c u e k).image ν), cur1⟩ o13 false →
      stOf adj g23 = St.q true ⟨some P23, ws2, some ((jix c' f s Rv).image ν), cur2⟩ o23 false →
      ∃ (cur1' cur2' : List ℕ) (j' : ℕ) (g12' g13' g23' : Hist), BL adj σ ν j' g12' ∧
        BL adj σ ν j' g13' ∧ BL adj σ ν j' g23' ∧ j ≤ j' ∧ k = f - s ∧
        cur1'.length = ν (c + u + k - 1) ∧ cur2'.length = ν (c' + f - 1) ∧
        (TS.exh ⟨some P12, ws1, some ((hix (c + u) e 0).image ν), cur1'⟩ ↔
          TS.exh ⟨some P2, ws2, some ((hix c' f Rv).image ν), cur2'⟩) ∧
        stOf adj g12' = St.q true ⟨some P2, ws2, some ((hix c' f Rv).image ν), cur2'⟩
          ⟨some P12, ws1, some ((hix (c + u) e 0).image ν), cur1'⟩ true ∧
        stOf adj g13' =
          (St.q true ⟨some P13, ws1, some ((b13 c u e k).image ν), cur1'⟩ o13 false).afterMark ∧
        stOf adj g23' =
          St.q true ⟨some P23, ws2, some ((jix c' f s Rv).image ν), cur2'⟩ o23 false := by
  have su := bs.su
  have hν := su.mono
  have hsup12 : ((hix (c + u) e 0).image ν).sup id = ν (c + u + e + 0) := hix_sup hν _ _ _
  have hsup13 : ((b13 c u e k).image ν).sup id = ν (c + u + e) := b13_sup hν hk1 hke
  have hsupH12 : ((hix c' f Rv).image ν).sup id = ν (c' + f + Rv) := hix_sup hν _ _ _
  have hsupH23 : ((jix c' f s Rv).image ν).sup id = ν (c' + f + Rv) := jix_sup hν hsf
  induction n with
  | zero =>
    intro i cur1 cur2 j g12 g13 g23 hi hc1 hp1 hc2 hl12 hl13 hl23 hs12 hs13 hs23
    obtain ⟨cur1', j1, g12a, g13a, hl12a, hl13a, hlen1, hj1, hs12a, hs13a⟩ := adv_in bs
      (by rw [hsup12, hsup13]; rfl) (ν (c + u + i))
      (Finset.mem_image.mpr ⟨c + u + i, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) hc1
      (by rw [hsup12]; exact hν (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hlt : x < c + u + i
        · left
          refine hp1 x ?_ hlt
          rcases mem_hix.mp hx with h | h <;> omega
        · right
          exact hν.monotone (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases mem_b13.mp hx with h | h | h
        · exact Or.inl (hp1 x h.1 (by omega))
        · right
          exact hν.monotone (by omega)
        · right
          exact hν.monotone (by omega))
      hl12 hl13 hs12 hs13
    have hmem13 : ν (c + u + i) ∈ (b13 c u e k).image ν :=
      Finset.mem_image.mpr ⟨c + u + i, mem_b13.mpr (Or.inr (Or.inl (by omega))), rfl⟩
    rw [ite_eq_left hmem13] at hs13a
    obtain ⟨hchk, hs12b⟩ := mark_okF bs hl12a hs12a (Option.some_ne_none _)
    rw [checkQ_in_F] at hchk
    have hkeq : k = f - s := by
      by_contra hcon
      have hke' : k = e := by
        rcases hkmin with h | h
        · exact h
        · exact absurd h hcon
      have hex1 : TS.exh ⟨some P12, ws1, some ((hix (c + u) e 0).image ν), cur1'⟩ := by
        rw [TS.exh_mk', hsup12, hlen1]
        refine ⟨hrootT1, fun q hq => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rcases mem_hix.mp hx with h | h
        · left
          exact hν.monotone (by omega)
        · right
          rw [h]
      have hex2 := hchk.mp hex1
      rw [TS.exh_mk', hsupH12] at hex2
      rcases hex2.2 (ν (c' + s + i + 1)) (Finset.mem_image.mpr
        ⟨c' + s + i + 1, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) with h | h
      · rw [hc2] at h
        have := hν.le_iff_le.mp h
        omega
      · have := hν.injective h
        omega
    refine ⟨cur1', cur2, j1, g12a, g13a, g23, hl12a, hl13a, hl23.mono' su hj1, hj1, hkeq, ?_, ?_,
      hchk, hs12b, hs13a, hs23⟩
    · rw [hlen1]
      congr 1
      omega
    · rw [hc2]
      congr 1
      omega
  | succ n ih =>
    intro i cur1 cur2 j g12 g13 g23 hi hc1 hp1 hc2 hl12 hl13 hl23 hs12 hs13 hs23
    -- a mark of the first tree
    obtain ⟨cur1', j1, g12a, g13a, hl12a, hl13a, hlen1, hj1, hs12a, hs13a⟩ := adv_in bs
      (by rw [hsup12, hsup13]; rfl) (ν (c + u + i))
      (Finset.mem_image.mpr ⟨c + u + i, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) hc1
      (by rw [hsup12]; exact hν (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hlt : x < c + u + i
        · left
          refine hp1 x ?_ hlt
          rcases mem_hix.mp hx with h | h <;> omega
        · right
          exact hν.monotone (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases mem_b13.mp hx with h | h | h
        · exact Or.inl (hp1 x h.1 (by omega))
        · right
          exact hν.monotone (by omega)
        · right
          exact hν.monotone (by omega))
      hl12 hl13 hs12 hs13
    have hnot13 : ν (c + u + i) ∉ (b13 c u e k).image ν := by
      intro hmem
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
      have := hν.injective hxe
      rcases mem_b13.mp hx with h | h | h <;> omega
    rw [ite_eq_right hnot13] at hs13a
    obtain ⟨-, hs12b⟩ := mark_okF bs hl12a hs12a (Option.some_ne_none _)
    -- a mark of the second tree
    have hc2' : cur2.length < ν (c' + s + i + 1) := by
      rw [hc2]
      exact hν (by omega)
    obtain ⟨cur2', j2, g12b, g23a, hl12b, hl23a, hlen2, hj2, hs12c, hs23a⟩ := adv_in bs
      (by rw [hsupH12, hsupH23]) (ν (c' + s + i + 1))
      (Finset.mem_image.mpr ⟨c' + s + i + 1, mem_hix.mpr (Or.inl ⟨by omega, by omega⟩), rfl⟩) hc2'
      (by rw [hsupH12]; exact hν (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hlt : x ≤ c' + s + i
        · left
          rw [hc2]
          exact hν.monotone hlt
        · right
          exact hν.monotone (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases mem_jix.mp hx with h | h | h
        · left
          rw [hc2]
          exact hν.monotone (by omega)
        · right
          exact hν.monotone (by omega)
        · right
          exact hν.monotone (by omega))
      hl12a (hl23.mono' su hj1) hs12b hs23
    have hnot23 : ν (c' + s + i + 1) ∉ (jix c' f s Rv).image ν := by
      intro hmem
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
      have := hν.injective hxe
      rcases mem_jix.mp hx with h | h | h <;> omega
    rw [ite_eq_right hnot23] at hs23a
    obtain ⟨-, hs12d⟩ := mark_okS bs hl12b hs12c (Option.some_ne_none _)
    obtain ⟨cur1'', cur2'', j', g12', g13', g23', n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ :=
      ih (i + 1) (by omega)
        (by rw [hlen1]; exact hν (by omega))
        (by
          intro x _ hx2
          rw [hlen1]
          exact hν.monotone (by omega))
        (by rw [hlen2, Nat.add_assoc (c' + s) i 1]) hl12b (hl13a.mono' su hj2) hl23a hs12d hs13a
        hs23a
    exact ⟨cur1'', cur2'', j', g12', g13', g23', n1, n2, n3, by omega, n5, n6, n7, n8, n9, n10, n11⟩

end PhaseThree

end OrdinalPartition

end

section

namespace OrdinalPartition

section InsideB

variable {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}

/-- The first phase of an inside play with at least two split words: the game of the first
two trees up to the junction of the second tree. -/
theorem inB_phase1 (bs : BSetup adj σ ν) (d : ℕ) (hd2 : 2 ≤ d) (h0 : 1 + 2 * d = σ []) :
    ∃ (c2 D i c' f s Rv : ℕ) (ws1 ws2 : List (List ℕ)) (Q1 : Finset ℕ) (cur1 cur2 : List ℕ)
      (j : ℕ) (g12 g13 g23 : Hist), i < D ∧ s < f ∧ BL adj σ ν j g12 ∧ BL adj σ ν j g13 ∧
      BL adj σ ν j g23 ∧ ws2.length + 1 = ν (c2 + i * d) ∧ cur2.length = ν (c' + s) ∧
      cur1.length < Q1.sup id ∧ ws1.length + 1 < ν (d - 1) ∧
      (∀ y ∈ Q1, y ≤ cur1.length ∨ y = Q1.sup id) ∧
      (∀ p ∈ (t1ix d).image ν, p ≤ ws1.length + 1 ∨ ν (d - 1) ≤ p) ∧
      stOf adj g12 = St.q true ⟨some ((t1ix d).image ν), ws1, some Q1, cur1⟩
        ⟨some ((t2ix c2 d D).image ν), ws2, some ((hix c' f Rv).image ν), cur2⟩ false ∧
      stOf adj g13 = St.q true
        ⟨some (rset ν (d - 1) (2 * d - 1) (2 * d - 1)), ws1, some {Q1.sup id}, cur1⟩ {} false ∧
      stOf adj g23 = St.q true {}
        ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)), ws2,
          some ((jix c' f s Rv).image ν), cur2⟩ true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  have h0' : (if true = true then 1 else 0) + 2 * d = σ [] := by simpa using h0
  have hI1 : ∀ x ∈ t1ix d, 0 ≤ x ∧ x < 2 * d := by
    intro x hx
    rcases mem_t1ix.mp hx with h | h | h <;> omega
  obtain ⟨h12, hl12, hs12⟩ := rootF1 bs (io := true) (d := d) h0' (by simp; omega) (t1ix d)
    (t1ix_card hd2) (j := 0) (j' := 2 * d) hI1 (by omega)
  obtain ⟨h13, hl13, hs13⟩ := rootF1 bs (io := true) (d := d) h0' (by simp; omega)
    (rix (d - 1) (2 * d - 1) (2 * d - 1)) (by rw [rix_card (by omega)]; omega) (j := 0)
    (j' := 2 * d)
    (fun x hx => by
      have := rix_bounds (j := 0) (lo := d - 1) (hi := 2 * d - 1) (top := 2 * d - 1) (by omega)
        (by omega) (by omega) x hx
      omega)
    (by omega)
  have hsupP1 : ((t1ix d).image ν).sup id = ν (2 * d - 1) := t1ix_sup hν hd2
  have hsupP13 : (rset ν (d - 1) (2 * d - 1) (2 * d - 1)).sup id = ν (2 * d - 1) :=
    rset_sup hν (by omega)
  have inv10 : SoloInv adj σ ν (fun _ _ => 0) (2 * d) ((t1ix d).image ν) (2 * d) [] none [] [] :=
    ⟨by
      simp only [wix_none, List.length_nil]
      rw [hsupP1]
      exact hpos _, fun _ => rfl, Pas.init _ _, fun Q hQ => by cases hQ⟩
  have hmem0 : ν 0 ∈ (t1ix d).image ν :=
    Finset.mem_image.mpr ⟨0, mem_t1ix.mpr (Or.inl (by omega)), rfl⟩
  have hmemB : ν (2 * d - 2) ∈ (t1ix d).image ν :=
    Finset.mem_image.mpr ⟨_, mem_t1ix.mpr (Or.inr (Or.inl rfl)), rfl⟩
  have hLB : ν (d - 1) ≤ ν (2 * d - 2) := hν.monotone (by omega)
  have hBtop : ν (2 * d - 2) < ν (2 * d - 1) := hν (by omega)
  have h0top : ν 0 < ν (2 * d - 1) := hν (by omega)
  have h0L : ν 0 < ν (d - 1) := hν (by omega)
  have hL : ∃ pB ∈ (t1ix d).image ν, ν (d - 1) ≤ pB ∧ pB < ((t1ix d).image ν).sup id :=
    ⟨ν (2 * d - 2), hmemB, hLB, by rw [hsupP1]; exact hBtop⟩
  -- the first mark of the first tree
  obtain ⟨ws1a, Q1a, cur1a, M1a, j1, h12a, hl12a, inv1a, hs12a, hj1, hskip, -, -⟩ :=
    solo_adv bs (fun _ _ => 0) inv10 hl12 hs12
      (Or.inr ⟨ν 0, hmem0, by simpa using hpos 0, by rw [hsupP1]; exact h0top⟩)
  have hw1a : ws1a.length + 1 < ν (d - 1) :=
    lt_of_le_of_lt (hskip (ν 0) hmem0 (by simpa using hpos 0) (by rw [hsupP1]; exact h0top)) h0L
  have hs12a' : stOf adj h12a =
      St.q true {} ⟨some ((t1ix d).image ν), ws1a, some Q1a, cur1a⟩ true :=
    (mark_ok bs hl12a hs12a).2.2
  have hne1a : ¬ TS.exh ⟨some ((t1ix d).image ν), ws1a, some Q1a, cur1a⟩ :=
    not_exh_of_pend_root ⟨ν (2 * d - 2), hmemB, by simp only [wix_some]; omega,
      by rw [hsupP1]; exact hBtop⟩
  -- the root of the second tree
  obtain ⟨D, hDe⟩ : ∃ D, σ h12a = D := ⟨_, rfl⟩
  have hI2 : ∀ x ∈ t2ix j1 d D, j1 ≤ x ∧ x < j1 + D * d + 1 := by
    intro x hx
    rcases mem_t2ix.mp hx with ⟨i, hi, rfl⟩ | rfl
    · have := lt_mul_of (d := d) hi
      omega
    · omega
  obtain ⟨h12b, hl12b, hchk, hs12b⟩ := rootS1 bs hl12a hs12a' (t2ix j1 d D)
    (by rw [hDe, t2ix_card (by omega)]) (j' := j1 + D * d + 1) hI2 (by omega)
  rw [ite_eq_right (fun hc : TS.complete ⟨some ((t1ix d).image ν), ws1a, some Q1a, cur1a⟩ => by
    simpa using hc.2.1), checkAt_in_F] at hchk
  have hne2 : ¬ TS.exh ⟨some ((t2ix j1 d D).image ν), [], none, []⟩ :=
    fun h => hne1a (hchk.mpr h)
  have hsupP2 : ((t2ix j1 d D).image ν).sup id = ν (j1 + D * d) := t2ix_sup hν (by omega)
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℕ → Hist → ℕ,
      ∀ i Ms, R2 (ν (j1 + i * d)) Ms = σ (base23 ν d j1 D i ++ Ms) := by
    classical
    refine ⟨fun w Ms => if h : ∃ i, ν (j1 + i * d) = w then
      σ (base23 ν d j1 D (Classical.choose h) ++ Ms) else 0, fun i Ms => ?_⟩
    have h : ∃ i', ν (j1 + i' * d) = ν (j1 + i * d) := ⟨i, rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc := hν.injective (Classical.choose_spec h)
    have hci : Classical.choose h = i := by
      have h1 : Classical.choose h * d = i * d := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1
    rw [hci]
  have inv20 : SoloInv adj σ ν R2 (j1 + D * d + 1) ((t2ix j1 d D).image ν) (j1 + D * d + 1) []
      none [] [] :=
    ⟨by
      simp only [wix_none, List.length_nil]
      rw [hsupP2]
      exact hpos _, fun _ => rfl, Pas.init _ _, fun Q hQ => by cases hQ⟩
  -- the first phase
  have key : ∃ (j' : ℕ) (ws1' : List (List ℕ)) (Q1' : Finset ℕ) (cur1' : List ℕ) (M1' : Hist)
      (ws2' : List (List ℕ)) (hd2' : Option (Finset ℕ)) (cur2' : List ℕ) (M2' : Hist)
      (h' : Hist), BL adj σ ν j' h' ∧
      SoloInv adj σ ν (fun _ _ => 0) (2 * d) ((t1ix d).image ν) j' ws1' (some Q1') cur1' M1' ∧
      SoloInv adj σ ν R2 (j1 + D * d + 1) ((t2ix j1 d D).image ν) j' ws2' hd2' cur2' M2' ∧
      stOf adj h' = St.q true ⟨some ((t2ix j1 d D).image ν), ws2', hd2', cur2'⟩
        ⟨some ((t1ix d).image ν), ws1', some Q1', cur1'⟩ true ∧
      ¬ ((∃ x ∈ Q1', cur1'.length < x ∧ x < Q1'.sup id) ∨
        (∃ p ∈ (t1ix d).image ν, ws1'.length + 1 < p ∧ p < ν (d - 1))) ∧
      ws1'.length + 1 < ν (d - 1) ∧
      ¬ TS.exh ⟨some ((t2ix j1 d D).image ν), ws2', hd2', cur2'⟩ := by
    by_cases pend : (∃ x ∈ Q1a, cur1a.length < x ∧ x < Q1a.sup id) ∨
        (∃ p ∈ (t1ix d).image ν, ws1a.length + 1 < p ∧ p < ν (d - 1))
    · obtain ⟨ws2a, Q2a, cur2a, M2a, j2, h12c, hl12c, inv2a, hs12c, hj2, -, -, -⟩ :=
        solo_adv bs R2 inv20 hl12b hs12b (pend_of_not_exh hne2)
      obtain ⟨-, hs12c'⟩ := mark_okS bs hl12c hs12c (Option.some_ne_none _)
      obtain ⟨j', ws1', Q1', cur1', M1', ws2', hd2', cur2', M2', h', k1, k2, k3, k4, k5, k6, k7,
        -⟩ := loopB1 bs (fun _ _ => 0) R2 (ν (d - 1)) hL
          (smu ((t1ix d).image ν) ws1a (some Q1a) cur1a) rfl (inv1a.mono su (by omega)) inv2a
          hl12c hs12c' (by simpa using hw1a)
          (pend.imp (fun ⟨x, hx⟩ => ⟨Q1a, rfl, x, hx⟩)
            (fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, by simpa using h1, h2⟩))
      exact ⟨j', ws1', Q1', cur1', M1', ws2', hd2', cur2', M2', h', k1, k2, k3, k4, k5, k6, k7⟩
    · exact ⟨_, ws1a, Q1a, cur1a, M1a, [], none, [], [], h12b, hl12b,
        inv1a.mono su (by omega), inv20, hs12b, pend, hw1a, hne2⟩
  obtain ⟨jb, ws1, Q1, cur1, M1, ws2, hd2, cur2, M2, hb, hlb, inv1, inv2, hsb, hnp, hwL, hne2b⟩ :=
    key
  -- the history of the first tree in its game with the third tree
  obtain ⟨hl13b, hs13b⟩ := inv1.pas h13 true (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) {} false
    hl13 hs13 (by rw [hsupP13, hsupP1])
    (by
      intro p hp hle
      simp only [Option.map_some, wix_some] at hle
      obtain ⟨x, hx, rfl⟩ := mem_rset.mp hp
      have : ν (d - 1) ≤ ν x := hν.monotone (by omega)
      omega)
  -- the junction of the second tree
  obtain ⟨i, c', f, s, Rv, ws2', cur2', jc, g12, g23, hiD, hsf, hlg12, hlg23, hjc, hws2, hcur2, -,
    hsg12, hsg23⟩ := t2_junction bs (by omega) h0 R2 hR2 inv2 hlb (Option.some_ne_none _) hsb
      hne2b
  refine ⟨j1, D, i, c', f, s, Rv, ws1, ws2', Q1, cur1, cur2', jc, g12, h13 ++ M1, g23, hiD, hsf,
    hlg12, hl13b.mono' su hjc, hlg23, hws2, hcur2, inv1.cur_lt hν, hwL, ?_, ?_, hsg12, hs13b,
    hsg23⟩
  · intro y hy
    by_contra hcon
    push Not at hcon
    have hle : y ≤ Q1.sup id := Finset.le_sup (f := id) hy
    exact hnp (Or.inl ⟨y, hy, hcon.1, by omega⟩)
  · intro p hp
    by_contra hcon
    push Not at hcon
    exact hnp (Or.inr ⟨p, hp, hcon.1, hcon.2⟩)

/-- The remaining phases of an inside play with at least two split words. -/
theorem inB_phase2 (bs : BSetup adj σ ν) {d : ℕ} (hd2 : 2 ≤ d) {c2 D i c' f s Rv : ℕ}
    {ws1 ws2 : List (List ℕ)} {Q1 : Finset ℕ} {cur1 cur2 : List ℕ} {j : ℕ} {g12 g13 g23 : Hist}
    (hiD : i < D) (hsf : s < f) (hl12 : BL adj σ ν j g12) (hl13 : BL adj σ ν j g13)
    (hl23 : BL adj σ ν j g23) (hws2 : ws2.length + 1 = ν (c2 + i * d))
    (hcur2 : cur2.length = ν (c' + s)) (hcm1 : cur1.length < Q1.sup id)
    (hwL : ws1.length + 1 < ν (d - 1)) (hQ1 : ∀ y ∈ Q1, y ≤ cur1.length ∨ y = Q1.sup id)
    (hP1 : ∀ p ∈ (t1ix d).image ν, p ≤ ws1.length + 1 ∨ ν (d - 1) ≤ p)
    (hs12 : stOf adj g12 = St.q true ⟨some ((t1ix d).image ν), ws1, some Q1, cur1⟩
      ⟨some ((t2ix c2 d D).image ν), ws2, some ((hix c' f Rv).image ν), cur2⟩ false)
    (hs13 : stOf adj g13 = St.q true
      ⟨some (rset ν (d - 1) (2 * d - 1) (2 * d - 1)), ws1, some {Q1.sup id}, cur1⟩ {} false)
    (hs23 : stOf adj g23 = St.q true {}
      ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)), ws2,
        some ((jix c' f s Rv).image ν), cur2⟩ true) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  have su := bs.su
  have hν := su.mono
  have hpos := su.pos
  have hmul := lt_mul_of (d := d) hiD
  have hsupP1 : ((t1ix d).image ν).sup id = ν (2 * d - 1) := t1ix_sup hν hd2
  have hsupP13 : (rset ν (d - 1) (2 * d - 1) (2 * d - 1)).sup id = ν (2 * d - 1) :=
    rset_sup hν (by omega)
  have hsupP2 : ((t2ix c2 d D).image ν).sup id = ν (c2 + D * d) := t2ix_sup hν (by omega)
  have hsupP23 : (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)).sup id = ν (c2 + D * d) :=
    rset_sup hν (by omega)
  have hLB : ν (d - 1) ≤ ν (2 * d - 2) := hν.monotone (by omega)
  have hLB' : ν (d - 1) < ν (2 * d - 2) := hν (by omega)
  have hBtop : ν (2 * d - 2) < ν (2 * d - 1) := hν (by omega)
  have hLtop : ν (d - 1) < ν (2 * d - 1) := hν (by omega)
  have hK : 1 ≤ f - s := by omega
  have hmemL : ν (d - 1) ∈ rset ν (d - 1) (2 * d - 1) (2 * d - 1) :=
    mem_rset.mpr ⟨d - 1, Or.inl ⟨le_rfl, by omega⟩, rfl⟩
  have hr : T1root (ν (2 * d - 2)) (rset ν (d - 1) (2 * d - 1) (2 * d - 1))
      ((t1ix d).image ν) :=
    ⟨mem_rset.mpr ⟨2 * d - 2, Or.inl ⟨by omega, by omega⟩, rfl⟩,
      Finset.mem_image.mpr ⟨_, mem_t1ix.mpr (Or.inr (Or.inl rfl)), rfl⟩,
      by rw [hsupP13]; exact hBtop,
      fun p hp => by
        obtain ⟨x, hx, rfl⟩ := mem_rset.mp hp
        rcases hx with hx | hx
        · exact Or.inl (hν.monotone (by omega))
        · right
          rw [hsupP13, hx]⟩
  -- the first tree turns to the third tree
  have reg1 : (TV.mk (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) ((t1ix d).image ν) ws1
      (some ({Q1.sup id}, Q1)) cur1).Reg :=
    reg_of_Bdone (hsupP13.trans hsupP1.symm) (by simp) (by simpa using hcm1)
      (by rw [hsupP13]; omega)
      (by
        intro y hy
        rcases hP1 y hy with h | h
        · exact Or.inl h
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases mem_t1ix.mp hx with hx | hx | hx
          · have := hν (show x < d - 1 by omega)
            omega
          · right; right
            intro p hp hplt
            obtain ⟨x', hx', rfl⟩ := mem_rset.mp hp
            rw [hsupP13] at hplt
            have := hν.lt_iff_lt.mp hplt
            rw [hx]
            exact hν.monotone (by rcases hx' with h' | h' <;> omega)
          · right; left
            rw [hsupP1, hx])
      hQ1
  have hw0 : (TV.mk (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) ((t1ix d).image ν) ws1
      (some ({Q1.sup id}, Q1)) cur1).w0 = ws1.length + 1 := by simp [TV.w0]
  have hne1 : ¬ (TV.mk (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) ((t1ix d).image ν) ws1
      (some ({Q1.sup id}, Q1)) cur1).A.exh := by
    rw [TV.A_exh_iff]
    intro h
    rcases h.1 (ν (d - 1)) hmemL with h1 | h1
    · rw [hw0] at h1
      omega
    · have h1' : ν (d - 1) = (rset ν (d - 1) (2 * d - 1) (2 * d - 1)).sup id := h1
      rw [hsupP13] at h1'
      omega
  obtain ⟨v1a, j1, g13a, g12a, hl13a, hl12a, reg1a, k1a, hd1a, -, hs13a, hdis1, hskip1, -, -, hj1,
    -⟩ := advK bs _ reg1 hne1 hl13 hl12 hs13 hs12
  have hPA1a : v1a.PA = rset ν (d - 1) (2 * d - 1) (2 * d - 1) := k1a.pa
  have hPB1a : v1a.PB = (t1ix d).image ν := k1a.pb
  have hw1a : v1a.w0 < ν (2 * d - 2) := by
    have := hskip1 (ν (d - 1)) hmemL (by rw [hw0]; exact hwL) (by
      change ν (d - 1) < (rset ν (d - 1) (2 * d - 1) (2 * d - 1)).sup id
      rw [hsupP13]
      exact hLtop)
    omega
  have hne1a : ¬ v1a.A.exh := by
    rw [TV.A_exh_iff]
    intro h
    rcases h.1 (ν (2 * d - 2)) (by rw [hPA1a]; exact hr.memA) with h1 | h1
    · omega
    · rw [hPA1a, hsupP13] at h1
      omega
  have hs12a : stOf adj g12a = St.q true v1a.B
      ⟨some ((t2ix c2 d D).image ν), ws2, some ((hix c' f Rv).image ν), cur2⟩ false := by
    rcases hdis1 with ⟨h, -⟩ | h
    · exact absurd h hne1a
    · exact h
  have hs13a' : stOf adj g13a = St.q true {} v1a.A true := (mark_ok bs hl13a hs13a).2.2
  -- the third tree
  obtain ⟨D13, hD13e⟩ : ∃ D13, σ g13a = D13 := ⟨_, rfl⟩
  obtain ⟨D23, hD23e⟩ : ∃ D23, σ g23 = D23 := ⟨_, rfl⟩
  obtain ⟨g13b, hl13b, hchk13, hs13b⟩ := rootS1 bs hl13a hs13a'
    (rix j1 (j1 + D13) (j1 + D13 + D23))
    (by rw [hD13e, rix_card (by omega)]; omega) (j' := j1 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (TV.not_complete_A hd1a), checkAt_in_F] at hchk13
  have hne3 : ¬ TS.exh ⟨some (rset ν j1 (j1 + D13) (j1 + D13 + D23)), [], none, []⟩ :=
    fun h => hne1a (hchk13.mpr h)
  have hD13 : 1 ≤ D13 := by
    by_contra hcon
    exact hne3 ((exh_root_iff hν hpos (by omega)).mpr (by omega))
  obtain ⟨g23b, hl23b, hchk23, hs23b⟩ := rootS1 bs (hl23.mono' su hj1) hs23
    (rix (j1 + D13 - 1) (j1 + D13 + D23 - 1) (j1 + D13 + D23))
    (by rw [hD23e, rix_card (by omega)]; omega) (j' := j1 + D13 + D23 + 1)
    (rix_bounds (by omega) (by omega) (by omega)) (by omega)
  rw [ite_eq_right (fun hc : TS.complete ⟨some (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)),
    ws2, some ((jix c' f s Rv).image ν), cur2⟩ => by simpa using hc.2.1), checkAt_in_F] at hchk23
  have hpend23 : ∀ cur : List ℕ, ¬ TS.exh ⟨some (rset ν (c2 + i * d) (c2 + i * d + d)
      (c2 + D * d)), ws2, some ((jix c' f s Rv).image ν), cur⟩ := fun cur =>
    not_exh_of_pend_root ⟨ν (c2 + i * d + 1),
      mem_rset.mpr ⟨_, Or.inl ⟨by omega, by omega⟩, rfl⟩,
      by simp only [wix_some]; rw [hws2]; exact hν (by omega),
      by rw [hsupP23]; exact hν (by omega)⟩
  have hD23 : 1 ≤ D23 := by
    by_contra hcon
    exact hpend23 cur2 (hchk23.mpr ((exh_root_iff hν hpos (by omega)).mpr (by omega)))
  have reg3 : (TV.root ν j1 (j1 + D13) (j1 + D13 - 1) (j1 + D13 + D23 - 1)
      (j1 + D13 + D23)).Reg := root_reg hν hpos (by omega) (by omega) (by omega)
  have mrg3 : Mrg (rset ν j1 (j1 + D13) (j1 + D13 + D23))
      (rset ν (j1 + D13 - 1) (j1 + D13 + D23 - 1) (j1 + D13 + D23)) :=
    root_mrg hν (by omega) ⟨by omega, by omega⟩
  -- the game of the first and the third tree
  obtain ⟨v1b, v3b, j3, g13c, g12c, g23c, hl13c, hl12c, hl23c, hj3, hPA1b, hPB1b, hmode1b, -,
    reg3b, k3b, hd3b, ex3b, hs13c, hs12c, hs23c⟩ :=
    loopB2 bs hK hr (TV.root ν j1 (j1 + D13) (j1 + D13 - 1) (j1 + D13 + D23 - 1)
      (j1 + D13 + D23)).mu v1a _ rfl hPA1a hPB1a (Or.inl ⟨reg1a, hw1a⟩) reg3 root_junc mrg3 hne3
      hne1a hl13b (hl12a.mono' su (by omega)) hl23b hs13b hs12a hs23b
  obtain ⟨-, hs23d⟩ := mark_okS bs hl23c hs23c (Option.some_ne_none _)
  obtain ⟨v1c, c, u, e, j4, g13d, g12d, hl13d, hl12d, hj4, hin, hPA1c, hPB1c, hs13d, hs12d⟩ :=
    t1_finish13 bs hK hr hPA1b hPB1b hmode1b hl13c hl12c (Option.some_ne_none _) ex3b hs13c hs12c
  obtain ⟨PAc, PBc, ws1c, hdc, cur1c⟩ := v1c
  have hPAc : PAc = rset ν (d - 1) (2 * d - 1) (2 * d - 1) := hPA1c
  have hPBc : PBc = (t1ix d).image ν := hPB1c
  subst hPAc hPBc
  obtain ⟨he, -, hws1c, hhd, hprev, hclc⟩ := hin
  have hhd' : hdc = some ((b13 c u e (min (f - s) e)).image ν, (hix (c + u) e 0).image ν) := hhd
  subst hhd'
  have hws1c' : ws1c.length + 1 = ν (2 * d - 2) := hws1c
  have hprev' : ∀ x, c ≤ x → x < c + u → ν x ≤ cur1c.length := hprev
  have hclc' : cur1c.length < ν (c + u) := hclc
  obtain ⟨k, hk, hk1, hke⟩ : ∃ k, k = min (f - s) e ∧ 1 ≤ k ∧ k ≤ e :=
    ⟨_, rfl, le_min hK he, min_le_right _ _⟩
  have hkf : k ≤ f - s := by
    rw [hk]
    exact min_le_left _ _
  have hkmin : k = e ∨ k = f - s := by
    rcases min_choice (f - s) e with h | h
    · right
      rw [hk, h]
    · left
      rw [hk, h]
  have hs13d' : stOf adj g13d = St.q true ⟨some (rset ν (d - 1) (2 * d - 1) (2 * d - 1)), ws1c,
      some ((b13 c u e k).image ν), cur1c⟩ v3b.A false := by
    rw [hk]
    exact hs13d
  have hs12d' : stOf adj g12d = St.q true
      ⟨some ((t1ix d).image ν), ws1c, some ((hix (c + u) e 0).image ν), cur1c⟩
      ⟨some ((t2ix c2 d D).image ν), ws2, some ((hix c' f Rv).image ν), cur2⟩ false := hs12d
  have hrootT1 : ∀ p ∈ (t1ix d).image ν,
      p ≤ ws1c.length + 1 ∨ p = ((t1ix d).image ν).sup id := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    rw [hws1c', hsupP1]
    rcases mem_t1ix.mp hx with hx | hx | hx
    · exact Or.inl (hν.monotone (by omega))
    · left
      rw [hx]
    · right
      rw [hx]
  -- the game of the first two trees inside their current words
  obtain ⟨cur1d, cur2d, j5, g12e, g13e, g23e, hl12e, hl13e, hl23e, hj5, hkeq, hlen1d, hlen2d,
    hiff12, hs12e, hs13e, hs23e⟩ :=
    loopB3 bs hk1 hke hkf hkmin hsf hrootT1 (k - 1) 0 (by omega) (by simpa using hclc')
      (fun x h1 h2 => hprev' x h1 (by simpa using h2)) (by simpa using hcur2) hl12d hl13d
      (hl23c.mono' su hj4) hs12d' hs13d' hs23d
  obtain ⟨-, hs13f⟩ := mark_okF bs hl13e hs13e (Option.some_ne_none _)
  -- the game of the second and the third tree
  have hQ2 : ∀ y ∈ (hix c' f Rv).image ν,
      y ≤ cur2d.length ∨ y = ((hix c' f Rv).image ν).sup id := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hix_sup hν, hlen2d]
    rcases mem_hix.mp hx with h | h
    · exact Or.inl (hν.monotone (by omega))
    · right
      rw [h]
  have reg2 : (TV.mk (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)) ((t2ix c2 d D).image ν)
      ws2 (some ((jix c' f s Rv).image ν, (hix c' f Rv).image ν)) cur2d).Reg :=
    reg_of_Bdone (hsupP23.trans hsupP2.symm) ((jix_sup hν hsf).trans (hix_sup hν _ _ _).symm)
      (by rw [jix_sup hν hsf, hlen2d]; exact hν (by omega))
      (by rw [hsupP23, hws2]; exact hν (by omega))
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases mem_t2ix.mp hx with ⟨i', hi', rfl⟩ | rfl
        · by_cases hle : i' ≤ i
          · left
            rw [hws2]
            have := Nat.mul_le_mul_right d hle
            exact hν.monotone (by omega)
          · right; right
            intro p hp hplt
            obtain ⟨x', hx', rfl⟩ := mem_rset.mp hp
            rw [hsupP23] at hplt
            have h1 := hν.lt_iff_lt.mp hplt
            have h2 := lt_mul_of (d := d) (show i < i' by omega)
            exact hν.monotone (by rcases hx' with h' | h' <;> omega)
        · right; left
          rw [hsupP2])
      hQ2
  have nob2 : (TV.mk (rset ν (c2 + i * d) (c2 + i * d + d) (c2 + D * d)) ((t2ix c2 d D).image ν)
      ws2 (some ((jix c' f s Rv).image ν, (hix c' f Rv).image ν)) cur2d).NoB :=
    nob_of_Bdone hQ2 (by
      intro p hp hwp hps hpB
      obtain ⟨x, hx, rfl⟩ := mem_rset.mp hp
      obtain ⟨x2, hx2, hxe⟩ := Finset.mem_image.mp hpB
      have hxx := hν.injective hxe
      rw [hws2] at hwp
      rw [hsupP23] at hps
      have h1 := hν.lt_iff_lt.mp hwp
      have h2 := hν.lt_iff_lt.mp hps
      rcases mem_t2ix.mp hx2 with ⟨i', hi', hie⟩ | hie
      · rcases Nat.lt_or_ge i i' with h | h
        · have := lt_mul_of (d := d) h
          rcases hx with hx | hx <;> omega
        · have := Nat.mul_le_mul_right d h
          omega
      · omega)
  obtain ⟨v2e, v3e, j6, g23f, g12f, g13g, hl23f, hl12f, hl13g, reg2e, reg3e, k2e, k3e, hd2e, ex2e,
    ex3e, hs23f, hs13g, hN2, -, hj6⟩ :=
    loop_in bs _ _ v3b.swap rfl reg2 (reg3b.swap_of_exh ex3b) (hpend23 cur2d)
      (TV.nob_swap_of_exh reg3b ex3b) hl23e hl12e hl13e (by rw [TV.swap_A]; exact hs23e) hs12e
      (by rw [TV.swap_B]; exact hs13f)
  have hs12f := hN2 nob2
  -- the third tree is completed
  have bex3e : v3e.B.exh := k3e.bexh (by rw [TV.swap_B]; exact ex3b)
  obtain ⟨ws3, j7, f23, f13, hlf23, hlf13, hlen3, hsf23, hsf13, hj7⟩ :=
    fin2 bs v3e reg3e ex3e bex3e hl23f hl13g hs23f hs13g
  have hsf23' := compl_flipS bs hlf23 hsf23 (TV.not_complete_A hd2e)
  have hsf13' := compl_flipS bs hlf13 hsf13 (fun hc => by simpa using hc.2.1)
  have hc3A : TS.complete ⟨some v3e.PA, ws3, none, []⟩ := complete_mk hlen3
  have hc3B : TS.complete ⟨some v3e.PB, ws3, none, []⟩ :=
    complete_mk (by rw [hlen3]; exact reg3e.n_eq)
  -- the rest of the game of the first two trees
  have hsupQ12 : ((hix (c + u) e 0).image ν).sup id = ν (c + u + e + 0) := hix_sup hν _ _ _
  have hsupQ13 : ((b13 c u e k).image ν).sup id = ν (c + u + e) := b13_sup hν hk1 hke
  have hQ13 : ∀ y ∈ (b13 c u e k).image ν,
      y ≤ cur1d.length ∨ y = ((b13 c u e k).image ν).sup id := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hsupQ13, hlen1d]
    rcases mem_b13.mp hx with h | h | h
    · exact Or.inl (hν.monotone (by omega))
    · left
      rw [h]
    · right
      rw [h]
  have reg1f : (TV.mk ((t1ix d).image ν) (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) ws1c
      (some ((hix (c + u) e 0).image ν, (b13 c u e k).image ν)) cur1d).Reg :=
    reg_of_Bdone (hsupP1.trans hsupP13.symm) (by rw [hsupQ12, hsupQ13]; rfl)
      (by rw [hsupQ12, hlen1d]; exact hν (by omega)) (by rw [hsupP1, hws1c']; exact hBtop)
      (by
        intro y hy
        rcases hr.maxA y hy with h | h
        · left
          rw [hws1c']
          exact h
        · exact Or.inr (Or.inl h))
      hQ13
  have nob1f : (TV.mk ((t1ix d).image ν) (rset ν (d - 1) (2 * d - 1) (2 * d - 1)) ws1c
      (some ((hix (c + u) e 0).image ν, (b13 c u e k).image ν)) cur1d).NoB :=
    nob_of_Bdone hQ13 (by
      intro p hp hwp hps
      rcases hrootT1 p hp with h | h <;> omega)
  have ex1fB : TS.exh ⟨some (rset ν (d - 1) (2 * d - 1) (2 * d - 1)), ws1c,
      some ((b13 c u e k).image ν), cur1d⟩ := by
    rw [TS.exh_mk']
    refine ⟨fun p hp => ?_, hQ13⟩
    rw [hws1c']
    exact hr.maxA p hp
  have key12 : ∃ (v1d v2c : TV) (j8 : ℕ) (e12 e13 e23 : Hist), BL adj σ ν j8 e12 ∧
      BL adj σ ν j8 e13 ∧ BL adj σ ν j8 e23 ∧ v1d.Reg ∧ v2c.Reg ∧ v1d.hd ≠ none ∧ v1d.A.exh ∧
      v1d.B.exh ∧ v2c.A.exh ∧ v2c.B.exh ∧ stOf adj e12 = St.q true v2c.A v1d.A true ∧
      stOf adj e13 = St.q true v1d.B ⟨some v3e.PB, ws3, none, []⟩ false ∧
      stOf adj e23 = St.q true v2c.B ⟨some v3e.PA, ws3, none, []⟩ false := by
    by_cases hex : TS.exh ⟨some ((t1ix d).image ν), ws1c, some ((hix (c + u) e 0).image ν), cur1d⟩
    · have ex2B : v2e.B.exh := k2e.bexh (hiff12.mp hex)
      exact ⟨_, v2e.swap, j7, g12f, f13, f23, hl12f.mono' su hj7, hlf13, hlf23, reg1f,
        reg2e.swap_of_exh ex2e, Option.some_ne_none _, hex, ex1fB,
        by rw [TV.swap_A]; exact ex2B, by rw [TV.swap_B]; exact ex2e,
        by rw [TV.swap_A]; exact hs12f, hsf13', by rw [TV.swap_B]; exact hsf23'⟩
    · have hne2B : ¬ v2e.B.exh := fun h => hex (hiff12.mpr (k2e.nbexh nob2 h))
      obtain ⟨v1d, v2c, j8, e12, e13, e23, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
        -, -⟩ := loop_inS bs _ v2e.swap reg1f (reg2e.swap_of_exh ex2e)
          (by rw [TV.swap_A]; exact hne2B) (TV.nob_swap_of_exh reg2e ex2e) (hl12f.mono' su hj7)
          hlf13 hlf23 (by rw [TV.swap_A]; exact hs12f) hsf13' (by rw [TV.swap_B]; exact hsf23')
      exact ⟨v1d, v2c, j8, e12, e13, e23, n1, n2, n3, n4, n5, n8, n9, n6.bexh ex1fB, n10,
        n7.bexh (by rw [TV.swap_B]; exact ex2e), n11, n13 nob1f, n12⟩
  obtain ⟨v1d, v2c, j8, e12, e13, e23, hle12, hle13, hle23, reg1d, reg2c, hd1d, ex1dA, ex1dB,
    ex2cA, ex2cB, hse12, hse13, hse23⟩ := key12
  exact finish_in bs reg1d reg2c hd1d ex1dA ex1dB ex2cA ex2cB hc3B hc3A hle12 hle13 hle23 hse12
    hse13 hse23

/-- The architect loses an inside declaration with at least two split words. -/
theorem blue_inB (bs : BSetup adj σ ν) (d : ℕ) (hd2 : 2 ≤ d) (h0 : 1 + 2 * d = σ []) :
    ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  obtain ⟨c2, D, i, c', f, s, Rv, ws1, ws2, Q1, cur1, cur2, j, g12, g13, g23, hiD, hsf, hl12, hl13,
    hl23, hws2, hcur2, hcm1, hwL, hQ1, hP1, hs12, hs13, hs23⟩ := inB_phase1 bs d hd2 h0
  exact inB_phase2 bs hd2 hiD hsf hl12 hl13 hl23 hws2 hcur2 hcm1 hwL hQ1 hP1 hs12 hs13 hs23

/-- An inside declaration without split words is lost immediately. -/
theorem blue_in0 (bs : BSetup adj σ ν) (h0 : σ [] = 1) : False := by
  have hl : BL adj σ ν 0 ([] ++ [Sum.inl 1]) :=
    Lev.archStep (Lvl.nil 0) (by simp [St.kind, St.act]) (Set.mem_singleton_iff.mpr h0.symm)
  have hk : (stOf adj ([] ++ [Sum.inl 1])).kind = .done false := by
    rw [stOf_snoc_inl, stOf_nil]
    simp [St.stepA, St.act, St.kind]
  have := bs.win 0 _ false hl hk
  cases this

end InsideB

end OrdinalPartition

end

section

namespace OrdinalPartition

section Pure

variable {ν : ℕ → ℕ}

/-- Canonical cells preserve well-formedness. -/
theorem cell_wf (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i) (c : TS) (hwf : c.WF) (x b : ℕ) :
    (cell ν c x b).1.WF := by
  obtain ⟨r, ws, hd, cur⟩ := c
  cases r with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ : hd = none ∧ ws = [] ∧ cur = [] := hwf
    rw [cell_K0]
    have hb := hpos b
    have hsupP : ((Finset.Ico b (b + x + 2)).image ν).sup id = ν (b + x + 1) :=
      sup_image_Ico hν b (x + 1)
    have hsupc : ((Finset.Ico (fillEnd ν (b + x + 2) (ν b - 1))
        (fillEnd ν (b + x + 2) (ν b - 1) + 2)).image ν).sup id =
          ν (fillEnd ν (b + x + 2) (ν b - 1) + 1) :=
      sup_image_Ico hν (fillEnd ν (b + x + 2) (ν b - 1)) 1
    have hlen : (fillWords ν (b + x + 2) (ν b - 1)).length + 1 = ν b := by
      rw [fillWords_length]; omega
    change _ ∧ _ ∧ _ ∧ _
    refine ⟨by rw [hlen]; exact Finset.mem_image.mpr ⟨b, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      rfl⟩,
      by rw [hlen, hsupP]; exact hν (by omega), ?_, ?_⟩
    · simp only [dg_length]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · simp only [dg_length]
      rw [hsupc]
      exact hν (by omega)
  | some P =>
    cases hd with
    | none => simpa [cell] using hwf
    | some Q =>
      obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : ws.length + 1 ∈ P ∧ ws.length + 1 < P.sup id ∧
          cur.length ∈ Q ∧ cur.length < Q.sup id := hwf
      obtain ⟨hn1, hn2, hn3⟩ := nxt_spec hcQ
      obtain ⟨hp1, hp2, hp3⟩ := nxt_spec hwlt
      by_cases h1 : nxt Q cur.length < Q.sup id
      · rw [cell_K2 ν P ws Q cur x b h1]
        have hadd : cur.length + (nxt Q cur.length - cur.length) = nxt Q cur.length := by omega
        change _ ∧ _ ∧ _ ∧ _
        simp only [List.length_append, dg_length, hadd]
        exact ⟨hwP, hwlt, hn1, h1⟩
      · by_cases h2 : nxt P (ws.length + 1) < P.sup id
        · rw [cell_K1 ν P ws Q cur x b h1 h2]
          have hlen2 : (ws ++ [cur ++ dg ν b (Q.sup id - cur.length)] ++
              fillWords ν (b + (Q.sup id - cur.length))
                (nxt P (ws.length + 1) - (ws.length + 1) - 1)).length + 1 =
                  nxt P (ws.length + 1) := by
            simp only [List.length_append, fillWords_length, List.length_singleton]
            omega
          have hsupc : ((Finset.Ico
              (fillEnd ν (b + (Q.sup id - cur.length)) (nxt P (ws.length + 1) - (ws.length + 1) -
                1))
              (fillEnd ν (b + (Q.sup id - cur.length))
                (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 2)).image ν).sup id =
              ν (fillEnd ν (b + (Q.sup id - cur.length))
                (nxt P (ws.length + 1) - (ws.length + 1) - 1) + x + 1) :=
            sup_image_Ico hν (fillEnd ν (b + (Q.sup id - cur.length))
              (nxt P (ws.length + 1) - (ws.length + 1) - 1)) (x + 1)
          change _ ∧ _ ∧ _ ∧ _
          refine ⟨by rw [hlen2]; exact hp1, by rw [hlen2]; exact h2, ?_, ?_⟩
          · simp only [dg_length]
            exact Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
          · simp only [dg_length]
            rw [hsupc]
            exact hν (by omega)
        · rw [cell_K3 ν P ws Q cur x b h1 h2]
          have hsupP : nxt P (ws.length + 1) = P.sup id :=
            le_antisymm (nxt_le_sup _ _) (not_lt.mp h2)
          change (_ : ℕ) = _
          simp only [List.length_append, fillWords_length, List.length_singleton]
          omega

/-- A canonical cell keeps the root chunk. -/
theorem cell_root (c : TS) (P : Finset ℕ) (hr : c.root = some P) (x b : ℕ) :
    (cell ν c x b).1.root = some P := by
  obtain ⟨r, ws, hd, cur⟩ := c
  simp only at hr
  subst hr
  cases hd with
  | none => simp [cell]
  | some Q =>
    by_cases h1 : nxt Q cur.length < Q.sup id
    · rw [cell_K2 ν P ws Q cur x b h1]
    · by_cases h2 : nxt P (ws.length + 1) < P.sup id
      · rw [cell_K1 ν P ws Q cur x b h1 h2]
      · rw [cell_K3 ν P ws Q cur x b h1 h2]

/-- A canonical cell either stays in the same word and advances, or leaves the word. -/
theorem cell_advance (c : TS) (hwf : c.WF) (P Q : Finset ℕ) (hr : c.root = some P)
    (hh : c.hdr = some Q) (x b : ℕ) :
    c.words.length < (cell ν c x b).1.words.length ∨
      ((cell ν c x b).1.words = c.words ∧ (cell ν c x b).1.hdr = c.hdr ∧
        c.cur.length < (cell ν c x b).1.cur.length) := by
  obtain ⟨r, ws, hd, cur⟩ := c
  simp only at hr hh
  subst hr hh
  obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : ws.length + 1 ∈ P ∧ ws.length + 1 < P.sup id ∧
      cur.length ∈ Q ∧ cur.length < Q.sup id := hwf
  obtain ⟨hn1, hn2, hn3⟩ := nxt_spec hcQ
  by_cases h1 : nxt Q cur.length < Q.sup id
  · rw [cell_K2 ν P ws Q cur x b h1]
    right
    simp only [List.length_append, dg_length]
    exact ⟨trivial, trivial, by omega⟩
  · by_cases h2 : nxt P (ws.length + 1) < P.sup id
    · rw [cell_K1 ν P ws Q cur x b h1 h2]
      left
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [cell_K3 ν P ws Q cur x b h1 h2]
      left
      simp only [List.length_append, List.length_singleton]
      omega

end Pure

section Path

variable (ν : ℕ → ℕ)

/-- The canonical state after `k` cells of the path `L`. -/
def stAt (L : List ℕ) (k : ℕ) : TS := cst ν (L.take k)

/-- The address of the cell number `k` of the path `L`. -/
def adr (L : List ℕ) (k : ℕ) : ℕ := cd (L.take (k + 1))

/-- The first label index of the cell number `k` of the path `L`. -/
def bsAt (L : List ℕ) (k : ℕ) : ℕ := bs ν (L.take k) (L.getD k 0)

/-- The position of the canonical mark at the end of the cell number `k`. -/
def mkAt (L : List ℕ) (k : ℕ) : ℕ × ℕ :=
  ((stAt ν L (k + 1)).words.length + 1, (stAt ν L (k + 1)).cur.length)

variable {ν}

theorem take_succ_getD (L : List ℕ) {k : ℕ} (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L.getD k 0] := by
  rw [List.take_succ_eq_append_getElem hk, List.getD_eq_getElem _ _ hk]

@[simp] theorem stAt_zero (L : List ℕ) : stAt ν L 0 = {} := by simp [stAt]

theorem stAt_succ (L : List ℕ) {k : ℕ} (hk : k < L.length) :
    stAt ν L (k + 1) = (cell ν (stAt ν L k) (L.getD k 0) (bsAt ν L k)).1 := by
  simp only [stAt, bsAt]
  rw [take_succ_getD L hk, cst_snoc]

theorem en_adr (L : List ℕ) {k : ℕ} (hk : k < L.length) :
    en ν (adr L k) = (cell ν (stAt ν L k) (L.getD k 0) (bsAt ν L k)).2 := by
  simp only [stAt, bsAt, adr]
  rw [take_succ_getD L hk, en_snoc]

theorem adr_lt_succ (L : List ℕ) {k : ℕ} (hk : k + 1 < L.length) : adr L k < adr L (k + 1) := by
  simp only [adr]
  rw [take_succ_getD L hk]
  exact cd_lt_snoc _ _

theorem adr_strictMono (L : List ℕ) {k k' : ℕ} (hkk : k < k') (hk : k' < L.length) :
    adr L k < adr L k' := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkk with h | rfl
    · exact (ih h (by omega)).trans (adr_lt_succ L hk)
    · exact adr_lt_succ L hk

theorem lt_bsAt (L : List ℕ) (k : ℕ) : L.getD k 0 < bsAt ν L k := lt_bs ν _ _

/-- The cell number `k` starts after all cells with smaller addresses. -/
theorem en_lt_bsAt (L : List ℕ) {k : ℕ} (hk : k < L.length) {A : ℕ} (hA : A < adr L k) :
    en ν A < bsAt ν L k := by
  simp only [adr] at hA
  rw [take_succ_getD L hk, cd_snoc] at hA
  have := (en_strictMono ν).monotone (show A ≤ Nat.pair (cd (L.take k)) (L.getD k 0) by omega)
  simp only [bsAt, bs]
  omega

/-- A path whose canonical tree is complete exactly at its end. -/
structure VPath (ν : ℕ → ℕ) (L : List ℕ) : Prop where
  ne : L ≠ []
  inw : ∀ k, 0 < k → k < L.length → (stAt ν L k).hdr ≠ none
  fin : (stAt ν L L.length).hdr = none

variable (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i)

include hν hpos in
theorem stAt_wf (L : List ℕ) : ∀ k, k ≤ L.length → (stAt ν L k).WF := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [stAt_zero]
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro hk
    rw [stAt_succ L (by omega)]
    exact cell_wf hν hpos _ (ih (by omega)) _ _

theorem stAt_root_one (L : List ℕ) (hL : 0 < L.length) :
    (stAt ν L 1).root = some ((Finset.Ico (bsAt ν L 0) (bsAt ν L 0 + L.getD 0 0 + 2)).image ν) := by
  rw [stAt_succ L hL, stAt_zero, cell_K0]

theorem stAt_root (L : List ℕ) : ∀ k, 1 ≤ k → k ≤ L.length →
    (stAt ν L k).root = (stAt ν L 1).root := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · have : k = 0 := by omega
      subst this
      rfl
    · have h1 := ih (by omega) (by omega)
      rw [stAt_succ L (by omega)]
      rw [stAt_root_one L (by omega)] at h1 ⊢
      exact cell_root _ _ h1 _ _

include hν hpos in
/-- Along a path the pair (word index, digit count) increases lexicographically while the
states are inside words, and the header chunk only changes with the word. -/
theorem path_mono {L : List ℕ} (hV : VPath ν L) (a : ℕ) (ha : 1 ≤ a) :
    ∀ b, a ≤ b → b < L.length →
      (stAt ν L a).words.length < (stAt ν L b).words.length ∨
        ((stAt ν L b).words = (stAt ν L a).words ∧ (stAt ν L b).hdr = (stAt ν L a).hdr ∧
          (stAt ν L a).cur.length ≤ (stAt ν L b).cur.length ∧
          (a < b → (stAt ν L a).cur.length < (stAt ν L b).cur.length)) := by
  intro b hab
  induction b with
  | zero => omega
  | succ b ih =>
    intro hb
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [← h]
      exact Or.inr ⟨rfl, rfl, le_rfl, fun hlt => absurd hlt (lt_irrefl _)⟩
    · have hab' : a ≤ b := by omega
      have hwf := stAt_wf hν hpos L b (by omega)
      have hroot : (stAt ν L b).root = some _ :=
        (stAt_root L b (by omega) (by omega)).trans (stAt_root_one L (by omega))
      obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp (hV.inw b (by omega) (by omega))
      have hadv := cell_advance (ν := ν) _ hwf _ Q hroot hQ (L.getD b 0) (bsAt ν L b)
      rw [← stAt_succ L (by omega)] at hadv
      rcases ih hab' (by omega) with h1 | ⟨h1, h2, h3, h4⟩
      · rcases hadv with h5 | ⟨h5, -, -⟩
        · exact Or.inl (h1.trans h5)
        · left
          rw [h5]
          exact h1
      · rcases hadv with h5 | ⟨h5, h6, h7⟩
        · left
          rw [← h1]
          exact h5
        · right
          exact ⟨h5.trans h1, h6.trans h2, by omega, fun _ => by omega⟩

theorem TS.exh_mk (P Q : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    TS.exh ⟨some P, ws, some Q, cur⟩ ↔
      (∀ p ∈ P, p ≤ ws.length + 1 ∨ p = P.sup id) ∧ (∀ q ∈ Q, q ≤ cur.length ∨ q = Q.sup id) := by
  simp [TS.exh, TS.wi, TS.n, TS.m]

theorem TS.exh_mk_none (P : Finset ℕ) (ws : List (List ℕ)) (cur : List ℕ) :
    TS.exh ⟨some P, ws, none, cur⟩ ↔ (∀ p ∈ P, p ≤ ws.length ∨ p = P.sup id) := by
  simp [TS.exh, TS.wi, TS.n, TS.m]

include hν hpos in
/-- Distinct cells end at distinct marks. -/
theorem mkAt_injective {L : List ℕ} (hV : VPath ν L) {κ κ' : ℕ} (h1 : κ + 1 < L.length)
    (h2 : κ' + 1 < L.length) (he : mkAt ν L κ = mkAt ν L κ') : κ = κ' := by
  by_contra hne
  simp only [mkAt, Prod.mk.injEq, Nat.add_right_cancel_iff] at he
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases path_mono hν hpos hV (κ + 1) (by omega) (κ' + 1) (by omega) h2 with h3 | ⟨-, -, -, h4⟩
    · omega
    · have := h4 (by omega)
      omega
  · rcases path_mono hν hpos hV (κ' + 1) (by omega) (κ + 1) (by omega) h1 with h3 | ⟨-, -, -, h4⟩
    · omega
    · have := h4 (by omega)
      omega

include hν hpos in
/-- States inside the same word have the same header chunk. -/
theorem hdr_eq_of_words {L : List ℕ} (hV : VPath ν L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a < L.length) (hb' : b < L.length)
    (he : (stAt ν L a).words.length = (stAt ν L b).words.length) :
    (stAt ν L a).hdr = (stAt ν L b).hdr := by
  rcases Nat.le_total a b with h | h
  · rcases path_mono hν hpos hV a ha b h hb' with h3 | ⟨-, h4, -, -⟩
    · omega
    · exact h4.symm
  · rcases path_mono hν hpos hV b hb a h ha' with h3 | ⟨-, h4, -, -⟩
    · omega
    · exact h4

include hν hpos in
/-- The marks of a set of cells of a path lie in the header chunks of their words. -/
theorem marks_in_hdr {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ L.length) :
    ∀ Q', (stAt ν L k).hdr = some Q' → ∀ q, ((stAt ν L k).words.length + 1, q) ∈ M →
      q ∈ Q' ∧ q < Q'.sup id := by
  intro Q' hQ' q hq
  obtain ⟨κ, hκ, he⟩ := hM _ hq
  simp only [mkAt, Prod.mk.injEq, Nat.add_right_cancel_iff] at he
  have hklt : k < L.length := by
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h, hV.fin] at hQ'
      cases hQ'
    · exact h
  have hh := hdr_eq_of_words hν hpos hV (a := κ + 1) (b := k) (by omega) hk1 hκ hklt he.1.symm
  have hwf := stAt_wf hν hpos L (κ + 1) (by omega)
  have hroot : (stAt ν L (κ + 1)).root = some _ :=
    (stAt_root L (κ + 1) (by omega) (by omega)).trans (stAt_root_one L (by omega))
  rw [hQ'] at hh
  have : (stAt ν L (κ + 1)).cur.length ∈ Q' ∧
      (stAt ν L (κ + 1)).cur.length < Q'.sup id := by
    have := hwf
    unfold TS.WF at this
    rw [hroot, hh] at this
    exact ⟨this.2.2.1, this.2.2.2⟩
  rw [he.2]
  exact this

include hν hpos in
/-- The word index of a state inside a word belongs to the root chunk and is not its maximum. -/
theorem word_in_root {L : List ℕ} (hV : VPath ν L) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < L.length)
    {P : Finset ℕ} (hP : (stAt ν L 1).root = some P) :
    (stAt ν L k).words.length + 1 ∈ P ∧ (stAt ν L k).words.length + 1 < P.sup id := by
  have hwf := stAt_wf hν hpos L k (by omega)
  have hroot : (stAt ν L k).root = some P := (stAt_root L k hk1 (by omega)).trans hP
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp (hV.inw k (by omega) hk)
  unfold TS.WF at hwf
  rw [hroot, hQ] at hwf
  exact ⟨hwf.1, hwf.2.1⟩

include hν hpos in
/-- A state inside a word is exhausted in the induced view exactly when no later cell of the
path contributes a mark. -/
theorem ind_exh_iff {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < L.length) :
    (ind M (stAt ν L k)).exh ↔ ∀ κ, κ + 1 < L.length → mkAt ν L κ ∈ M → κ + 1 ≤ k := by
  have hwf := stAt_wf hν hpos L k (by omega)
  have hP1 := stAt_root_one (ν := ν) L (by omega)
  set P := (Finset.Ico (bsAt ν L 0) (bsAt ν L 0 + L.getD 0 0 + 2)).image ν with hPdef
  have hroot : (stAt ν L k).root = some P := (stAt_root L k hk1 (by omega)).trans hP1
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp (hV.inw k (by omega) hk)
  obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : (stAt ν L k).words.length + 1 ∈ P ∧
      (stAt ν L k).words.length + 1 < P.sup id ∧ (stAt ν L k).cur.length ∈ Q ∧
      (stAt ν L k).cur.length < Q.sup id := by
    have := hwf
    unfold TS.WF at this
    rw [hroot, hQ] at this
    exact this
  have hind : ind M (stAt ν L k) = ⟨some (restr P (fun p => p ∈ M.image Prod.fst)),
      (stAt ν L k).words,
      some (restr Q (fun q => ((stAt ν L k).words.length + 1, q) ∈ M)), (stAt ν L k).cur⟩ := by
    simp [ind, hroot, hQ]
  rw [hind, TS.exh_mk, sup_restr, sup_restr]
  constructor
  · rintro ⟨hr, hh⟩ κ hκ hκM
    by_contra hlt
    rcases path_mono hν hpos hV k hk1 (κ + 1) (by omega) hκ with h3 | ⟨h3, h4, -, h5⟩
    · obtain ⟨hw1, hw2⟩ := word_in_root hν hpos hV (k := κ + 1) (by omega) hκ hP1
      have hmem : (stAt ν L (κ + 1)).words.length + 1 ∈
          restr P (fun p => p ∈ M.image Prod.fst) :=
        mem_restr.mpr (Or.inl ⟨hw1, Finset.mem_image.mpr ⟨_, hκM, rfl⟩⟩)
      rcases hr _ hmem with h6 | h6 <;> omega
    · have hκM' : ((stAt ν L k).words.length + 1, (stAt ν L (κ + 1)).cur.length) ∈ M := by
        have : mkAt ν L κ = ((stAt ν L k).words.length + 1, (stAt ν L (κ + 1)).cur.length) := by
          simp only [mkAt, h3]
        rw [← this]
        exact hκM
      obtain ⟨hq1, hq2⟩ := marks_in_hdr hν hpos hV M hM hk1 (by omega) Q hQ _ hκM'
      have hmem : (stAt ν L (κ + 1)).cur.length ∈
          restr Q (fun q => ((stAt ν L k).words.length + 1, q) ∈ M) :=
        mem_restr.mpr (Or.inl ⟨hq1, hκM'⟩)
      have := h5 (by omega)
      rcases hh _ hmem with h6 | h6 <;> omega
  · intro hall
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rcases mem_restr.mp hp with ⟨-, hpk⟩ | rfl
      · obtain ⟨⟨p', q⟩, hpq, hfst⟩ := Finset.mem_image.mp hpk
        simp only at hfst
        subst hfst
        obtain ⟨κ, hκ, he⟩ := hM _ hpq
        have hle := hall κ hκ (he ▸ hpq)
        simp only [mkAt, Prod.mk.injEq] at he
        left
        rcases path_mono hν hpos hV (κ + 1) (by omega) k hle hk with h3 | ⟨h3, -, -, -⟩
        · omega
        · rw [he.1, ← h3]
      · exact Or.inr rfl
    · rcases mem_restr.mp hq with ⟨-, hqk⟩ | rfl
      · obtain ⟨κ, hκ, he⟩ := hM _ hqk
        have hle := hall κ hκ (he ▸ hqk)
        simp only [mkAt, Prod.mk.injEq, Nat.add_right_cancel_iff] at he
        left
        rcases path_mono hν hpos hV (κ + 1) (by omega) k hle hk with h3 | ⟨-, -, h4, -⟩
        · omega
        · rw [he.2]
          exact h4
      · exact Or.inr rfl

include hν hpos in
/-- A freshly rooted tree is exhausted in the induced view exactly when it has no marks. -/
theorem root_exh_iff {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ) {P : Finset ℕ}
    (hP : (stAt ν L 1).root = some P) :
    TS.exh ⟨some (restr P (fun p => p ∈ M.image Prod.fst)), [], none, []⟩ ↔ M = ∅ := by
  rw [TS.exh_mk_none, sup_restr]
  constructor
  · intro hall
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨κ, hκ, rfl⟩ := hM _ hm
    obtain ⟨hw1, hw2⟩ := word_in_root hν hpos hV (k := κ + 1) (by omega) hκ hP
    have hmem : (stAt ν L (κ + 1)).words.length + 1 ∈
        restr P (fun p => p ∈ M.image Prod.fst) :=
      mem_restr.mpr (Or.inl ⟨hw1, Finset.mem_image.mpr ⟨_, hm, rfl⟩⟩)
    rcases hall _ hmem with h6 | h6
    · simp at h6
    · omega
  · rintro rfl p hp
    rcases mem_restr.mp hp with ⟨-, hpk⟩ | rfl
    · simp at hpk
    · exact Or.inr rfl

include hν hpos in
theorem ind_complete_iff {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ)) {k : ℕ}
    (hk : k ≤ L.length) : (ind M (stAt ν L k)).complete ↔ k = L.length := by
  have hL : 0 < L.length := List.length_pos_iff.mpr hV.ne
  constructor
  · intro hc
    by_contra hne
    have hlt : k < L.length := by omega
    obtain ⟨hr, hh, -⟩ := hc
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp [ind] at hr
    · have := hV.inw k h0 hlt
      simp only [ind, Option.map_eq_none_iff] at hh
      exact this hh
  · rintro rfl
    have hwf := stAt_wf hν hpos L L.length le_rfl
    have hroot : (stAt ν L L.length).root = some _ :=
      (stAt_root L L.length (by omega) le_rfl).trans (stAt_root_one L hL)
    unfold TS.WF at hwf
    rw [hroot, hV.fin] at hwf
    refine ⟨by simp [ind, hroot], by simp [ind, hV.fin], ?_⟩
    simp only [ind, TS.n, hroot, Option.map_some, Option.getD_some, sup_restr]
    exact hwf

theorem ind_root_none_iff (L : List ℕ) (hL : 0 < L.length) (M : Finset (ℕ × ℕ)) {k : ℕ}
    (hk : k ≤ L.length) : (ind M (stAt ν L k)).root = none ↔ k = 0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := (stAt_root (ν := ν) L k (by omega) hk).trans (stAt_root_one L hL)
    simp [ind, h1] at h
  · rintro rfl
    simp [ind]

end Path

end OrdinalPartition

end

section

namespace OrdinalPartition

/-- The cell number `κ` of `L` ends with a mark that is made in the game against `L'`. -/
def Induced (L L' : List ℕ) (κ : ℕ) : Prop :=
  κ + 1 < L.length ∧ ∃ j, j < L'.length ∧ adr L κ < adr L' j ∧ adr L' j < adr L (κ + 1)

/-- The marks of the tree of `L` in the game against the tree of `L'`. -/
noncomputable def marks (ν : ℕ → ℕ) (L L' : List ℕ) : Finset (ℕ × ℕ) :=
  (@Finset.filter ℕ (fun κ => Induced L L' κ) (Classical.decPred _)
    (Finset.range L.length)).image (mkAt ν L)

section Merge

variable {ν : ℕ → ℕ}

theorem marks_sub (L L' : List ℕ) :
    ∀ m ∈ marks ν L L', ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ := by
  classical
  intro m hm
  obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hm
  exact ⟨κ, (Finset.mem_filter.mp hκ).2.1, rfl⟩

theorem mkAt_mem_marks (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i) {L : List ℕ} (hV : VPath ν L)
    (L' : List ℕ) {κ : ℕ} (hκ : κ + 1 < L.length) :
    mkAt ν L κ ∈ marks ν L L' ↔ Induced L L' κ := by
  classical
  constructor
  · intro hm
    obtain ⟨κ', hκ', he⟩ := Finset.mem_image.mp hm
    have hi := (Finset.mem_filter.mp hκ').2
    have := mkAt_injective hν hpos hV hi.1 hκ he
    exact this ▸ hi
  · intro hi
    exact Finset.mem_image.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩, rfl⟩

theorem adr_mono (L : List ℕ) {k k' : ℕ} (hkk : k ≤ k') (hk : k' < L.length) :
    adr L k ≤ adr L k' := by
  rcases Nat.eq_or_lt_of_le hkk with rfl | h
  · exact le_rfl
  · exact (adr_strictMono L h hk).le

theorem adr_lt_imp {L : List ℕ} {k k' : ℕ} (hk : k < L.length) (h : adr L k' < adr L k) :
    k' < k := by
  by_contra hge
  have := adr_mono L (not_lt.mp hge) (by
    by_contra hk'
    -- beyond the length the address is constant, so this case cannot occur
    have h1 : L.take (k' + 1) = L := List.take_of_length_le (by omega)
    have h2 : L.take (L.length - 1 + 1) = L := List.take_of_length_le (by omega)
    have h3 : adr L k' = adr L (L.length - 1) := by simp only [adr, h1, h2]
    have h4 := adr_mono L (show k ≤ L.length - 1 by omega) (by omega)
    omega)
  omega

/-- Some cell from number `k` on ends with a mark of the game exactly when a cell of the
other tree lies between the cell `k` and the last cell. -/
theorem exists_induced_iff (L L' : List ℕ)
    (hdis : ∀ a j, a < L.length → j < L'.length → adr L a ≠ adr L' j) {k : ℕ}
    (hk : k < L.length) :
    (∃ κ, k ≤ κ ∧ Induced L L' κ) ↔
      ∃ j, j < L'.length ∧ adr L k < adr L' j ∧ adr L' j < adr L (L.length - 1) := by
  constructor
  · rintro ⟨κ, hkκ, hκ, j, hj, h1, h2⟩
    exact ⟨j, hj, lt_of_le_of_lt (adr_mono L hkκ (by omega)) h1,
      lt_of_lt_of_le h2 (adr_mono L (by omega) (by omega))⟩
  · rintro ⟨j, hj, h1, h2⟩
    have key : ∀ n k, L.length - 1 - k = n → k < L.length → adr L k < adr L' j →
        ∃ κ, k ≤ κ ∧ Induced L L' κ := by
      intro n
      induction n with
      | zero =>
        intro k hn hk hlt
        have : k = L.length - 1 := by omega
        subst this
        omega
      | succ n ih =>
        intro k hn hk hlt
        by_cases hc : adr L' j < adr L (k + 1)
        · exact ⟨k, le_rfl, by omega, j, hj, hlt, hc⟩
        · have hne := hdis (k + 1) j (by omega) hj
          obtain ⟨κ, hκ1, hκ2⟩ := ih (k + 1) (by omega) (by omega) (by omega)
          exact ⟨κ, by omega, hκ2⟩
    exact key _ k rfl hk h1

variable (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i)

include hν hpos in
theorem exh_iff_adr {L : List ℕ} (hV : VPath ν L) (L' : List ℕ)
    (hdis : ∀ a j, a < L.length → j < L'.length → adr L a ≠ adr L' j) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < L.length) :
    (ind (marks ν L L') (stAt ν L k)).exh ↔
      ¬ ∃ j, j < L'.length ∧ adr L k < adr L' j ∧ adr L' j < adr L (L.length - 1) := by
  rw [ind_exh_iff hν hpos hV _ (marks_sub L L') hk1 hk, ← exists_induced_iff L L' hdis hk]
  constructor
  · rintro hall ⟨κ, hkκ, hκ⟩
    have := hall κ hκ.1 ((mkAt_mem_marks hν hpos hV L' hκ.1).mpr hκ)
    omega
  · intro hno κ hκ hm
    by_contra hlt
    exact hno ⟨κ, by omega, (mkAt_mem_marks hν hpos hV L' hκ).mp hm⟩

include hν hpos in
theorem root_exh_iff_adr {L : List ℕ} (hV : VPath ν L) (L' : List ℕ)
    (hdis : ∀ a j, a < L.length → j < L'.length → adr L a ≠ adr L' j) {P : Finset ℕ}
    (hP : (stAt ν L 1).root = some P) :
    TS.exh ⟨some (restr P (fun p => p ∈ (marks ν L L').image Prod.fst)), [], none, []⟩ ↔
      ¬ ∃ j, j < L'.length ∧ adr L 0 < adr L' j ∧ adr L' j < adr L (L.length - 1) := by
  have hL : 0 < L.length := List.length_pos_iff.mpr hV.ne
  rw [root_exh_iff hν hpos hV _ (marks_sub L L') hP, ← exists_induced_iff L L' hdis hL]
  constructor
  · rintro hM ⟨κ, -, hκ⟩
    have := (mkAt_mem_marks hν hpos hV L' hκ.1).mpr hκ
    rw [hM] at this
    simp at this
  · intro hno
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨κ, hκ, rfl⟩ := marks_sub L L' m hm
    exact hno ⟨κ, Nat.zero_le _, (mkAt_mem_marks hν hpos hV L' hκ).mp hm⟩

end Merge

section PathPlay

variable {adj : Model → Model → Bool} {al : ℕ → Hist → Set ℕ} {ν : ℕ → ℕ}

/-- A cell of a path that is not its first cell, in the game. -/
theorem path_cell_play (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < L.length) {h : Hist} (hl : Lev adj al ν (bsAt ν L i) h) {io : Bool} {o : TS}
    {t : Bool} (hs : stOf adj h = St.q io (ind M (stAt ν L i)) o t) :
    ∃ h', Lev adj al ν (en ν (adr L i)) h' ∧
      stOf adj h' = cellOut adj M io o t (stAt ν L (i + 1)) := by
  have hwf := stAt_wf su.mono su.pos L i (by omega)
  have hroot : (stAt ν L i).root = some _ :=
    (stAt_root L i hi1 (by omega)).trans (stAt_root_one L (by omega))
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp (hV.inw i (by omega) hi)
  have hMi := marks_in_hdr su.mono su.pos hV M hM (k := i + 1) (by omega) (by omega)
  rw [stAt_succ L hi] at hMi ⊢
  rw [en_adr L hi]
  rcases hc : stAt ν L i with ⟨r, ws, hd, cur⟩
  rw [hc] at hwf hroot hQ hs hMi
  simp only at hroot hQ
  subst hroot hQ
  exact (cell_play su hal M hwf _ _ (lt_bsAt L i).le hMi hl hs).2

/-- The first cell of the first tree, in the game. -/
theorem path_cell0_F (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ) (io : Bool)
    (hio : io = true → 2 ≤ (rootIdx ν M (L.getD 0 0) (bsAt ν L 0)).card) :
    ∃ h', Lev adj al ν (en ν (adr L 0)) h' ∧
      stOf adj h' = cellOut adj M io {} false (stAt ν L 1) := by
  have hL : 0 < L.length := List.length_pos_iff.mpr hV.ne
  have hMi := marks_in_hdr su.mono su.pos hV M hM (k := 1) le_rfl (by omega)
  rw [stAt_succ L hL, stAt_zero] at hMi ⊢
  rw [en_adr L hL, stAt_zero]
  exact (cell0_play_F su hal M _ _ (lt_bsAt L 0).le io hio hMi).2

/-- The first cell of the second tree, in the game. -/
theorem path_cell0_S (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    {L : List ℕ} (hV : VPath ν L) (M : Finset (ℕ × ℕ))
    (hM : ∀ m ∈ M, ∃ κ, κ + 1 < L.length ∧ m = mkAt ν L κ)
    {h : Hist} (hl : Lev adj al ν (bsAt ν L 0) h) {io : Bool} {o : TS}
    (hs : stOf adj h = St.q io {} o true)
    (hroot : (St.q io ⟨some (restr ((Finset.Ico (bsAt ν L 0)
        (bsAt ν L 0 + L.getD 0 0 + 2)).image ν) (fun p => p ∈ M.image Prod.fst)), [], none, []⟩
          o true).afterRoot =
      St.q io ⟨some (restr ((Finset.Ico (bsAt ν L 0) (bsAt ν L 0 + L.getD 0 0 + 2)).image ν)
        (fun p => p ∈ M.image Prod.fst)), [], none, []⟩ o true) :
    ∃ h', Lev adj al ν (en ν (adr L 0)) h' ∧
      stOf adj h' = cellOut adj M io o true (stAt ν L 1) := by
  have hL : 0 < L.length := List.length_pos_iff.mpr hV.ne
  have hMi := marks_in_hdr su.mono su.pos hV M hM (k := 1) le_rfl (by omega)
  rw [stAt_succ L hL, stAt_zero] at hMi ⊢
  rw [en_adr L hL, stAt_zero]
  exact (cell0_play_S su hal M _ _ (lt_bsAt L 0).le hMi hl hs hroot).2

end PathPlay

/-- Two valid paths whose cells have distinct addresses, the first one starting first. -/
structure MergeCtx (ν : ℕ → ℕ) (LT LS : List ℕ) : Prop where
  vT : VPath ν LT
  vS : VPath ν LS
  dis : ∀ a j, a < LT.length → j < LS.length → adr LT a ≠ adr LS j
  first : adr LT 0 < adr LS 0

/-- A cell of the other path lies between the cell `k` and the last cell. -/
def NE (L L' : List ℕ) (k : ℕ) : Prop :=
  ∃ j, j < L'.length ∧ adr L k < adr L' j ∧ adr L' j < adr L (L.length - 1)

section Checks

variable {ν : ℕ → ℕ} {LT LS : List ℕ}

theorem VPath.two_le (hV : VPath ν LT) : 2 ≤ LT.length := by
  have hL : 0 < LT.length := List.length_pos_iff.mpr hV.ne
  by_contra hlt
  have h1 : LT.length = 1 := by omega
  have h2 := hV.fin
  rw [h1, stAt_succ LT hL, stAt_zero, cell_K0] at h2
  simp at h2

theorem chk_T (ctx : MergeCtx ν LT LS) {i i' : ℕ} (hi : i + 1 < LT.length)
    (hi' : i' < LS.length) (h1 : adr LT i < adr LS i') (h2 : adr LS i' < adr LT (i + 1)) :
    (adr LS (LS.length - 1) < adr LT (LT.length - 1) → (NE LT LS (i + 1) ↔ NE LS LT i')) ∧
    (¬ adr LS (LS.length - 1) < adr LT (LT.length - 1) → NE LS LT i') := by
  refine ⟨fun hio => ⟨?_, ?_⟩, fun hio => ?_⟩
  · rintro ⟨j, hj, h3, -⟩
    exact ⟨i + 1, by omega, h2, lt_of_lt_of_le h3 (adr_mono LS (by omega) (by omega))⟩
  · rintro ⟨j, hj, h3, h4⟩
    have hij : i < j := adr_lt_imp hj (h1.trans h3)
    exact ⟨LS.length - 1, by omega,
      lt_of_le_of_lt (adr_mono LT (show i + 1 ≤ j by omega) hj) h4, hio⟩
  · have hne := ctx.dis (LT.length - 1) (LS.length - 1) (by omega) (by omega)
    exact ⟨LT.length - 1, by omega,
      lt_of_lt_of_le h2 (adr_mono LT (by omega) (by omega)), by omega⟩

theorem chk_S (ctx : MergeCtx ν LT LS) {i i' : ℕ} (hi : i < LT.length)
    (hi' : i' + 1 < LS.length) (h1 : adr LS i' < adr LT i) (h2 : adr LT i < adr LS (i' + 1)) :
    (adr LS (LS.length - 1) < adr LT (LT.length - 1) → NE LT LS i) ∧
    (¬ adr LS (LS.length - 1) < adr LT (LT.length - 1) → (NE LS LT (i' + 1) ↔ NE LT LS i)) := by
  have hne := ctx.dis (LT.length - 1) (LS.length - 1) (by omega) (by omega)
  refine ⟨fun hio => ?_, fun hio => ⟨?_, ?_⟩⟩
  · exact ⟨LS.length - 1, by omega,
      lt_of_lt_of_le h2 (adr_mono LS (by omega) (by omega)), hio⟩
  · rintro ⟨j, hj, h3, -⟩
    exact ⟨i' + 1, by omega, h2, lt_of_lt_of_le h3 (adr_mono LT (by omega) (by omega))⟩
  · rintro ⟨j, hj, h3, h4⟩
    have hij : i' < j := adr_lt_imp hj (h1.trans h3)
    exact ⟨LT.length - 1, by omega,
      lt_of_le_of_lt (adr_mono LS (show i' + 1 ≤ j by omega) hj) h4, by omega⟩

theorem chk_root (ctx : MergeCtx ν LT LS) {i : ℕ} (hi : i < LT.length)
    (h1 : adr LS 0 < adr LT i) (h0 : ∀ k, k < i → adr LT k < adr LS 0) :
    (adr LS (LS.length - 1) < adr LT (LT.length - 1) → (NE LT LS i ↔ NE LS LT 0)) ∧
    (¬ adr LS (LS.length - 1) < adr LT (LT.length - 1) → NE LS LT 0) := by
  have hLS := ctx.vS.two_le
  have hne := ctx.dis (LT.length - 1) (LS.length - 1) (by omega) (by omega)
  refine ⟨fun hio => ⟨?_, ?_⟩, fun hio => ?_⟩
  · rintro ⟨j, hj, h3, -⟩
    exact ⟨i, hi, h1, lt_of_lt_of_le h3 (adr_mono LS (by omega) (by omega))⟩
  · rintro ⟨j, hj, h3, h4⟩
    have hij : i ≤ j := by
      by_contra hlt
      have := h0 j (by omega)
      omega
    exact ⟨LS.length - 1, by omega, lt_of_le_of_lt (adr_mono LT hij hj) h4, hio⟩
  · exact ⟨LT.length - 1, by omega,
      lt_of_lt_of_le h1 (adr_mono LT (by omega) (by omega)), by omega⟩

end Checks

end OrdinalPartition

end

section

namespace OrdinalPartition

section MergeMain

variable {adj : Model → Model → Bool} {al : ℕ → Hist → Set ℕ} {ν : ℕ → ℕ}

@[simp] theorem ind_words (M : Finset (ℕ × ℕ)) (c : TS) : (ind M c).words = c.words := rfl

theorem ind_empty (M : Finset (ℕ × ℕ)) : ind M {} = {} := rfl

/-- The invariant of the merge of two canonical trees. -/
def MInv (adj : Model → Model → Bool) (al : ℕ → Hist → Set ℕ) (ν : ℕ → ℕ) (LT LS : List ℕ)
    (io : Bool) (i i' : ℕ) : Prop :=
  ∃ A h, Lev adj al ν (en ν A) h ∧ (∀ k, k < i → adr LT k ≤ A) ∧ (∀ k, k < i' → adr LS k ≤ A) ∧
    (∀ k, i ≤ k → k < LT.length → A < adr LT k) ∧ (∀ k, i' ≤ k → k < LS.length → A < adr LS k) ∧
    ((i < LT.length ∧ (i' < LS.length → adr LT i < adr LS i') ∧
        stOf adj h = St.q io (ind (marks ν LT LS) (stAt ν LT i))
          (ind (marks ν LS LT) (stAt ν LS i')) false) ∨
     (i' < LS.length ∧ (i < LT.length → adr LS i' < adr LT i) ∧
        stOf adj h = St.q io (ind (marks ν LS LT) (stAt ν LS i'))
          (ind (marks ν LT LS) (stAt ν LT i)) true))

/-- The merge reaches a finished position whose result is the adjacency of the two trees. -/
def MGoal (adj : Model → Model → Bool) (al : ℕ → Hist → Set ℕ) (ν : ℕ → ℕ) (LT LS : List ℕ) :
    Prop :=
  ∃ j h, Lev adj al ν j h ∧ (stOf adj h).kind =
    .done (adj (ofWords (stAt ν LT LT.length).words) (ofWords (stAt ν LS LS.length).words))

theorem merge_steps (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    {LT LS : List ℕ} (ctx : MergeCtx ν LT LS) (io : Bool)
    (hio : io = true ↔ adr LS (LS.length - 1) < adr LT (LT.length - 1)) :
    ∀ n i i', 1 ≤ i → i ≤ LT.length → i' ≤ LS.length →
      (LT.length - i) + (LS.length - i') = n → MInv adj al ν LT LS io i i' →
      MGoal adj al ν LT LS := by
  have hLT := ctx.vT.two_le
  have hLS := ctx.vS.two_le
  have hdis' : ∀ a j, a < LS.length → j < LT.length → adr LS a ≠ adr LT j :=
    fun a j ha hj => (ctx.dis j a hj ha).symm
  have ctx' : ∀ a j, a < LT.length → j < LS.length → adr LT a ≠ adr LS j := ctx.dis
  intro n
  induction n with
  | zero =>
    rintro i i' hi1 hi hi' hn ⟨A, h, hl, hA1, hA2, hA3, hA4, hc⟩
    rcases hc with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
  | succ n ih =>
    rintro i i' hi1 hi hi' hn ⟨A, h, hl, hA1, hA2, hA3, hA4, hc⟩
    rcases hc with ⟨hiT, hnext, hs⟩ | ⟨hiS, hnext, hs⟩
    · -- the first tree plays its cell number `i`
      have hlb : Lev adj al ν (bsAt ν LT i) h :=
        hl.mono' su (en_lt_bsAt LT hiT (hA3 i le_rfl hiT)).le
      obtain ⟨h', hl', hs'⟩ := path_cell_play su hal ctx.vT (marks ν LT LS) (marks_sub LT LS)
        hi1 hiT hlb hs
      have hB1 : ∀ k, k < i + 1 → adr LT k ≤ adr LT i := fun k hk => adr_mono LT (by omega) hiT
      have hB2 : ∀ k, k < i' → adr LS k ≤ adr LT i :=
        fun k hk => (hA2 k hk).trans (hA3 i le_rfl hiT).le
      have hB3 : ∀ k, i + 1 ≤ k → k < LT.length → adr LT i < adr LT k :=
        fun k hk hk' => adr_strictMono LT (by omega) hk'
      have hB4 : ∀ k, i' ≤ k → k < LS.length → adr LT i < adr LS k :=
        fun k hk hk' => lt_of_lt_of_le (hnext (by omega)) (adr_mono LS hk hk')
      unfold cellOut at hs'
      by_cases hlast : i + 1 = LT.length
      · have hh : (stAt ν LT (i + 1)).hdr = none := by rw [hlast]; exact ctx.vT.fin
        rw [ite_eq_left hh, St.q_afterComplete] at hs'
        by_cases hS : i' = LS.length
        · have hcomp : (ind (marks ν LS LT) (stAt ν LS i')).complete :=
            (ind_complete_iff su.mono su.pos ctx.vS _ hi').mpr hS
          rw [ite_eq_left hcomp] at hs'
          refine ⟨_, h', hl', ?_⟩
          rw [hs', St.kind_fin, hlast, hS]
          simp
        · have hcomp : ¬ (ind (marks ν LS LT) (stAt ν LS i')).complete :=
            fun hc => hS ((ind_complete_iff su.mono su.pos ctx.vS _ hi').mp hc)
          rw [ite_eq_right hcomp] at hs'
          simp only [Bool.not_false] at hs'
          exact ih (i + 1) i' (by omega) (by omega) hi' (by omega)
            ⟨adr LT i, h', hl', hB1, hB2, hB3, hB4,
              Or.inr ⟨by omega, fun hlt => by omega, hs'⟩⟩
      · have hh : (stAt ν LT (i + 1)).hdr ≠ none := ctx.vT.inw (i + 1) (by omega) (by omega)
        rw [ite_eq_right hh] at hs'
        have hmk : ((stAt ν LT (i + 1)).words.length + 1, (stAt ν LT (i + 1)).cur.length) =
            mkAt ν LT i := rfl
        rw [hmk] at hs'
        have hindiff : Induced LT LS i ↔ (i' < LS.length ∧ adr LS i' < adr LT (i + 1)) := by
          constructor
          · rintro ⟨-, j, hj, h1, h2⟩
            have hji : i' ≤ j := by
              by_contra hlt
              have := hA2 j (by omega)
              have := hA3 i le_rfl hiT
              omega
            exact ⟨by omega, lt_of_le_of_lt (adr_mono LS hji hj) h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, i', h1, hnext h1, h2⟩
        by_cases hind : Induced LT LS i
        · obtain ⟨hi'lt, hlt⟩ := hindiff.mp hind
          rw [ite_eq_left ((mkAt_mem_marks su.mono su.pos ctx.vT LS (by omega)).mpr hind),
            St.q_afterMark] at hs'
          have hncomp : ¬ (ind (marks ν LS LT) (stAt ν LS i')).complete := fun hc => by
            have := (ind_complete_iff su.mono su.pos ctx.vS _ hi').mp hc
            omega
          rw [ite_eq_right hncomp] at hs'
          simp only [Bool.not_false] at hs'
          by_cases hi'0 : i' = 0
          · rw [ite_eq_left ((ind_root_none_iff LS (by omega) _ hi').mpr hi'0)] at hs'
            exact ih (i + 1) i' (by omega) (by omega) hi' (by omega)
              ⟨adr LT i, h', hl', hB1, hB2, hB3, hB4, Or.inr ⟨hi'lt, fun _ => hlt, hs'⟩⟩
          · have hcheck : St.checkQ io false (ind (marks ν LT LS) (stAt ν LT (i + 1)))
                (ind (marks ν LS LT) (stAt ν LS i')) := by
              have hc := chk_T ctx (i := i) (i' := i') (by omega) hi'lt (hnext hi'lt) hlt
              have e1 := exh_iff_adr su.mono su.pos ctx.vT LS ctx.dis (k := i + 1) (by omega)
                (by omega)
              have e2 := exh_iff_adr su.mono su.pos ctx.vS LT hdis' (k := i') (by omega) hi'lt
              simp only [St.checkQ, St.checkAt, Bool.false_eq_true, ite_false]
              by_cases hb : io = true
              · rw [ite_eq_left hb, e1, e2]
                exact not_congr (hc.1 (hio.mp hb))
              · rw [ite_eq_right hb, e2]
                exact not_not.mpr (hc.2 (fun hlt' => hb (hio.mpr hlt')))
            rw [ite_eq_right (fun hr => hi'0 ((ind_root_none_iff LS (by omega) _ hi').mp hr)),
              ite_eq_left hcheck] at hs'
            exact ih (i + 1) i' (by omega) (by omega) hi' (by omega)
              ⟨adr LT i, h', hl', hB1, hB2, hB3, hB4, Or.inr ⟨hi'lt, fun _ => hlt, hs'⟩⟩
        · rw [ite_eq_right (fun hm => hind ((mkAt_mem_marks su.mono su.pos ctx.vT LS
            (by omega)).mp hm))] at hs'
          refine ih (i + 1) i' (by omega) (by omega) hi' (by omega)
            ⟨adr LT i, h', hl', hB1, hB2, hB3, hB4, Or.inl ⟨by omega, fun hlt => ?_, hs'⟩⟩
          have h1 := ctx.dis (i + 1) i' (by omega) hlt
          have h2 : ¬ adr LS i' < adr LT (i + 1) := fun hc => hind (hindiff.mpr ⟨hlt, hc⟩)
          omega
    · -- the second tree plays its cell number `i'`
      have hB1 : ∀ k, k < i → adr LT k ≤ adr LS i' :=
        fun k hk => (hA1 k hk).trans (hA4 i' le_rfl hiS).le
      have hB2 : ∀ k, k < i' + 1 → adr LS k ≤ adr LS i' := fun k hk => adr_mono LS (by omega) hiS
      have hB3 : ∀ k, i ≤ k → k < LT.length → adr LS i' < adr LT k :=
        fun k hk hk' => lt_of_lt_of_le (hnext (by omega)) (adr_mono LT hk hk')
      have hB4 : ∀ k, i' + 1 ≤ k → k < LS.length → adr LS i' < adr LS k :=
        fun k hk hk' => adr_strictMono LS (by omega) hk'
      have hlb : Lev adj al ν (bsAt ν LS i') h :=
        hl.mono' su (en_lt_bsAt LS hiS (hA4 i' le_rfl hiS)).le
      have hplay : ∃ h', Lev adj al ν (en ν (adr LS i')) h' ∧
          stOf adj h' = cellOut adj (marks ν LS LT) io (ind (marks ν LT LS) (stAt ν LT i)) true
            (stAt ν LS (i' + 1)) := by
        by_cases hi'0 : i' = 0
        · subst hi'0
          rw [stAt_zero, ind_empty] at hs
          refine path_cell0_S su hal ctx.vS (marks ν LS LT) (marks_sub LS LT) hlb hs ?_
          rw [St.q_afterRoot, ite_eq_left rfl]
          have hP := stAt_root_one (ν := ν) LS (by omega)
          have e2 := root_exh_iff_adr su.mono su.pos ctx.vS LT hdis' hP
          by_cases hTc : i = LT.length
          · have hcomp : (ind (marks ν LT LS) (stAt ν LT i)).complete :=
              (ind_complete_iff su.mono su.pos ctx.vT _ hi).mpr hTc
            rw [ite_eq_left hcomp, ite_eq_left]
            rw [e2]
            rintro ⟨j, hj, h1, -⟩
            have := hA1 j (by omega)
            have := hA4 0 le_rfl (by omega)
            omega
          · have hcomp : ¬ (ind (marks ν LT LS) (stAt ν LT i)).complete :=
              fun hc => hTc ((ind_complete_iff su.mono su.pos ctx.vT _ hi).mp hc)
            rw [ite_eq_right hcomp, ite_eq_left]
            have hc := chk_root ctx (i := i) (by omega) (hnext (by omega))
              (fun k hk => lt_of_le_of_lt (hA1 k hk) (hA4 0 le_rfl (by omega)))
            have e1 := exh_iff_adr su.mono su.pos ctx.vT LS ctx.dis (k := i) hi1 (by omega)
            simp only [St.checkAt, Bool.false_eq_true, ite_false]
            by_cases hb : io = true
            · rw [ite_eq_left hb, e1, e2]
              exact not_congr (hc.1 (hio.mp hb))
            · rw [ite_eq_right hb, e2]
              exact not_not.mpr (hc.2 (fun hlt' => hb (hio.mpr hlt')))
        · exact path_cell_play su hal ctx.vS (marks ν LS LT) (marks_sub LS LT) (by omega) hiS
            hlb hs
      obtain ⟨h', hl', hs'⟩ := hplay
      unfold cellOut at hs'
      by_cases hlast : i' + 1 = LS.length
      · have hh : (stAt ν LS (i' + 1)).hdr = none := by rw [hlast]; exact ctx.vS.fin
        rw [ite_eq_left hh, St.q_afterComplete] at hs'
        by_cases hT : i = LT.length
        · have hcomp : (ind (marks ν LT LS) (stAt ν LT i)).complete :=
            (ind_complete_iff su.mono su.pos ctx.vT _ hi).mpr hT
          rw [ite_eq_left hcomp] at hs'
          refine ⟨_, h', hl', ?_⟩
          rw [hs', St.kind_fin, hlast, hT]
          simp
        · have hcomp : ¬ (ind (marks ν LT LS) (stAt ν LT i)).complete :=
            fun hc => hT ((ind_complete_iff su.mono su.pos ctx.vT _ hi).mp hc)
          rw [ite_eq_right hcomp] at hs'
          simp only [Bool.not_true] at hs'
          exact ih i (i' + 1) hi1 hi (by omega) (by omega)
            ⟨adr LS i', h', hl', hB1, hB2, hB3, hB4,
              Or.inl ⟨by omega, fun hlt => by omega, hs'⟩⟩
      · have hh : (stAt ν LS (i' + 1)).hdr ≠ none := ctx.vS.inw (i' + 1) (by omega) (by omega)
        rw [ite_eq_right hh] at hs'
        have hmk : ((stAt ν LS (i' + 1)).words.length + 1, (stAt ν LS (i' + 1)).cur.length) =
            mkAt ν LS i' := rfl
        rw [hmk] at hs'
        have hindiff : Induced LS LT i' ↔ (i < LT.length ∧ adr LT i < adr LS (i' + 1)) := by
          constructor
          · rintro ⟨-, j, hj, h1, h2⟩
            have hji : i ≤ j := by
              by_contra hlt
              have := hA1 j (by omega)
              have := hA4 i' le_rfl hiS
              omega
            exact ⟨by omega, lt_of_le_of_lt (adr_mono LT hji hj) h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, i, h1, hnext h1, h2⟩
        by_cases hind : Induced LS LT i'
        · obtain ⟨hilt, hlt⟩ := hindiff.mp hind
          rw [ite_eq_left ((mkAt_mem_marks su.mono su.pos ctx.vS LT (by omega)).mpr hind),
            St.q_afterMark] at hs'
          have hncomp : ¬ (ind (marks ν LT LS) (stAt ν LT i)).complete := fun hc => by
            have := (ind_complete_iff su.mono su.pos ctx.vT _ hi).mp hc
            omega
          have hcheck : St.checkQ io true (ind (marks ν LS LT) (stAt ν LS (i' + 1)))
              (ind (marks ν LT LS) (stAt ν LT i)) := by
            have hc := chk_S ctx (i := i) (i' := i') hilt (by omega) (hnext hilt) hlt
            have e1 := exh_iff_adr su.mono su.pos ctx.vT LS ctx.dis (k := i) hi1 hilt
            have e2 := exh_iff_adr su.mono su.pos ctx.vS LT hdis' (k := i' + 1) (by omega)
              (by omega)
            simp only [St.checkQ, St.checkAt, ite_true]
            by_cases hb : io = true
            · rw [ite_eq_left hb, e1]
              exact not_not.mpr (hc.1 (hio.mp hb))
            · rw [ite_eq_right hb, e1, e2]
              exact not_congr (hc.2 (fun hlt' => hb (hio.mpr hlt')))
          rw [ite_eq_right hncomp,
            ite_eq_right (fun hr => by
              have := (ind_root_none_iff LT (by omega) _ hi).mp hr
              omega),
            ite_eq_left hcheck] at hs'
          simp only [Bool.not_true] at hs'
          exact ih i (i' + 1) hi1 hi (by omega) (by omega)
            ⟨adr LS i', h', hl', hB1, hB2, hB3, hB4, Or.inl ⟨hilt, fun _ => hlt, hs'⟩⟩
        · rw [ite_eq_right (fun hm => hind ((mkAt_mem_marks su.mono su.pos ctx.vS LT
            (by omega)).mp hm))] at hs'
          refine ih i (i' + 1) hi1 hi (by omega) (by omega)
            ⟨adr LS i', h', hl', hB1, hB2, hB3, hB4, Or.inr ⟨by omega, fun hlt => ?_, hs'⟩⟩
          have h1 := ctx.dis i (i' + 1) hlt (by omega)
          have h2 : ¬ adr LT i < adr LS (i' + 1) := fun hc => hind (hindiff.mpr ⟨hlt, hc⟩)
          omega

/-- Two canonical trees whose cells have distinct addresses are the outcome of a level play. -/
theorem merge_play (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    {LT LS : List ℕ} (ctx : MergeCtx ν LT LS) : MGoal adj al ν LT LS := by
  classical
  have hLT := ctx.vT.two_le
  have hLS := ctx.vS.two_le
  obtain ⟨io, hio⟩ : ∃ io : Bool, io = true ↔ adr LS (LS.length - 1) < adr LT (LT.length - 1) :=
    ⟨decide (adr LS (LS.length - 1) < adr LT (LT.length - 1)), by simp⟩
  have hroot1 := stAt_root_one (ν := ν) LT (by omega)
  have hio' : io = true →
      2 ≤ (rootIdx ν (marks ν LT LS) (LT.getD 0 0) (bsAt ν LT 0)).card := by
    intro hb
    have hne : NE LT LS 0 := ⟨0, by omega, ctx.first,
      lt_of_le_of_lt (adr_mono LS (Nat.zero_le _) (by omega)) (hio.mp hb)⟩
    obtain ⟨κ, -, hκ⟩ := (exists_induced_iff LT LS ctx.dis (k := 0) (by omega)).mpr hne
    have hm := (mkAt_mem_marks su.mono su.pos ctx.vT LS hκ.1).mpr hκ
    obtain ⟨hw1, hw2⟩ := word_in_root su.mono su.pos ctx.vT (k := κ + 1) (by omega) hκ.1 hroot1
    obtain ⟨i0, hi0, hi0e⟩ := Finset.mem_image.mp hw1
    have hsup : ((Finset.Ico (bsAt ν LT 0) (bsAt ν LT 0 + LT.getD 0 0 + 2)).image ν).sup id =
        ν (bsAt ν LT 0 + LT.getD 0 0 + 1) := sup_image_Ico su.mono _ (LT.getD 0 0 + 1)
    rw [hsup, ← hi0e] at hw2
    have hlt := su.mono.lt_iff_lt.mp hw2
    have hi0' := Finset.mem_Ico.mp hi0
    have h1 : i0 ∈ rootIdx ν (marks ν LT LS) (LT.getD 0 0) (bsAt ν LT 0) :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hi0'.1, hlt⟩, by
          rw [hi0e]
          exact Finset.mem_image.mpr ⟨_, hm, rfl⟩⟩))
    have h2 : bsAt ν LT 0 + LT.getD 0 0 + 1 ∈
        rootIdx ν (marks ν LT LS) (LT.getD 0 0) (bsAt ν LT 0) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    calc 2 = ({i0, bsAt ν LT 0 + LT.getD 0 0 + 1} : Finset ℕ).card := by
          rw [Finset.card_pair (by omega)]
      _ ≤ _ := Finset.card_le_card (by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact h1
          · rw [Finset.mem_singleton.mp hy]; exact h2)
  obtain ⟨h', hl', hs'⟩ := path_cell0_F (adj := adj) su hal ctx.vT (marks ν LT LS)
    (marks_sub LT LS) io hio'
  have hB1 : ∀ k, k < 1 → adr LT k ≤ adr LT 0 := fun k hk => by
    have : k = 0 := by omega
    rw [this]
  have hB2 : ∀ k, k < 0 → adr LS k ≤ adr LT 0 := fun k hk => by omega
  have hB3 : ∀ k, 1 ≤ k → k < LT.length → adr LT 0 < adr LT k :=
    fun k hk hk' => adr_strictMono LT (by omega) hk'
  have hB4 : ∀ k, 0 ≤ k → k < LS.length → adr LT 0 < adr LS k :=
    fun k _ hk' => lt_of_lt_of_le ctx.first (adr_mono LS (Nat.zero_le _) hk')
  unfold cellOut at hs'
  have hh : (stAt ν LT 1).hdr ≠ none := ctx.vT.inw 1 (by omega) (by omega)
  rw [ite_eq_right hh] at hs'
  have hmk : ((stAt ν LT 1).words.length + 1, (stAt ν LT 1).cur.length) = mkAt ν LT 0 := rfl
  rw [hmk] at hs'
  have hindiff : Induced LT LS 0 ↔ adr LS 0 < adr LT 1 := by
    constructor
    · rintro ⟨-, j, hj, h1, h2⟩
      exact lt_of_le_of_lt (adr_mono LS (Nat.zero_le _) hj) h2
    · intro h2
      exact ⟨by omega, 0, by omega, ctx.first, h2⟩
  have hempty : (ind (marks ν LS LT) (stAt ν LS 0)) = {} := by rw [stAt_zero, ind_empty]
  by_cases hind : Induced LT LS 0
  · rw [ite_eq_left ((mkAt_mem_marks su.mono su.pos ctx.vT LS (by omega)).mpr hind),
      St.q_afterMark, ite_eq_right (by simp [TS.complete]), ite_eq_left rfl] at hs'
    simp only [Bool.not_false] at hs'
    rw [← hempty] at hs'
    exact merge_steps su hal ctx io hio _ 1 0 le_rfl (by omega) (Nat.zero_le _) rfl
      ⟨adr LT 0, h', hl', hB1, hB2, hB3, hB4,
        Or.inr ⟨by omega, fun _ => hindiff.mp hind, hs'⟩⟩
  · rw [ite_eq_right (fun hm => hind ((mkAt_mem_marks su.mono su.pos ctx.vT LS (by omega)).mp hm))]
      at hs'
    rw [← hempty] at hs'
    refine merge_steps su hal ctx io hio _ 1 0 le_rfl (by omega) (Nat.zero_le _) rfl
      ⟨adr LT 0, h', hl', hB1, hB2, hB3, hB4, Or.inl ⟨by omega, fun hlt => ?_, hs'⟩⟩
    have h1 := ctx.dis 1 0 (by omega) hlt
    have h2 : ¬ adr LS 0 < adr LT 1 := fun hc => hind (hindiff.mpr hc)
    omega

end MergeMain

end OrdinalPartition

end

section

namespace OrdinalPartition

section OrderLemmas

theorem tupleOf_lt {A : Type} [LinearOrder A] (d : A) :
    ∀ (p : List A) (n : ℕ) (a a' : A) (s s' : List A), p.length < n → a < a' →
      tupleOf d n (p ++ a :: s) < tupleOf d n (p ++ a' :: s') := by
  intro p
  induction p with
  | nil =>
    intro n a a' s s' hn haa
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    exact Prod.Lex.left _ _ haa
  | cons c p ih =>
    intro n a a' s s' hn haa
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    exact Prod.Lex.right _ (ih n a a' s s' (by simp at hn; omega) haa)

theorem wordOfList_lt_of_split {p : List ℕ} {a a' : ℕ} {s s' : List ℕ} (h : a < a')
    (hl : (p ++ a :: s).length = (p ++ a' :: s').length) :
    wordOfList (p ++ a :: s) < wordOfList (p ++ a' :: s') := by
  unfold wordOfList
  rw [hl]
  exact Sigma.Lex.right _ _ (tupleOf_lt 0 p _ a a' s s' (by simp) h)

theorem ofWords_lt_of_length {F F' : List (List ℕ)} (h : F.length < F'.length) :
    ofWords F < ofWords F' := Sigma.Lex.left _ _ h

theorem sigma_tupleOf_lt {A : Type} [LinearOrder A] (d : A) (l l' : List A) (n n' : ℕ)
    (hn : n = n') (h : tupleOf d n' l < tupleOf d n' l') :
    @LT.lt (Words A) _ ⟨n, tupleOf d n l⟩ ⟨n', tupleOf d n' l'⟩ := by
  subst hn
  exact Sigma.Lex.right _ _ h

theorem tupleOf_map_lt {A B : Type} [LinearOrder B] (d : B) (f : A → B) (W : List A) (u u' : A)
    (R R' : List A) (n : ℕ) (hn : W.length < n) (h : f u < f u') :
    tupleOf d n ((W ++ u :: R).map f) < tupleOf d n ((W ++ u' :: R').map f) := by
  rw [List.map_append, List.map_cons, List.map_append, List.map_cons]
  exact tupleOf_lt d _ n _ _ _ _ (by simpa using hn) h

theorem ofWords_lt_of_split {W : List (List ℕ)} {u u' : List ℕ} {R R' : List (List ℕ)}
    (h : wordOfList u < wordOfList u') (hl : (W ++ u :: R).length = (W ++ u' :: R').length) :
    ofWords (W ++ u :: R) < ofWords (W ++ u' :: R') :=
  sigma_tupleOf_lt (A := Words ℕ) _ _ _ _ _ hl
    (tupleOf_map_lt _ wordOfList W u u' R R' _ (by simp) h)

theorem tupleList_length {A : Type} : ∀ {n : ℕ} (t : Tuple A n), (tupleList t).length = n := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    change ((ofLex t).1 :: tupleList (ofLex t).2).length = n + 1
    rw [List.length_cons, ih]

theorem tuple_lt_split {A : Type} [LinearOrder A] : ∀ {n : ℕ} (t t' : Tuple A n), t < t' →
    ∃ p a a' s s', tupleList t = p ++ a :: s ∧ tupleList t' = p ++ a' :: s' ∧ a < a' := by
  intro n
  induction n with
  | zero =>
    intro t t' h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro t t' h
    rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, h2⟩
    · exact ⟨[], (ofLex t).1, (ofLex t').1, tupleList (ofLex t).2, tupleList (ofLex t').2,
        rfl, rfl, h1⟩
    · obtain ⟨p, a, a', s, s', e1, e2, haa⟩ := ih _ _ h2
      refine ⟨(ofLex t).1 :: p, a, a', s, s', ?_, ?_, haa⟩
      · change (ofLex t).1 :: tupleList (ofLex t).2 = _
        rw [e1]; rfl
      · change (ofLex t').1 :: tupleList (ofLex t').2 = _
        rw [e2, h1]; rfl

/-- The list of the digit lists of the words of a vertex. -/
def listOf (x : Model) : List (List ℕ) := (tupleList x.2).map (fun w => tupleList w.2)

theorem listOf_length (x : Model) : (listOf x).length = x.1 := by
  simp [listOf, tupleList_length]

/-- The first difference between two vertices of the model. -/
theorem model_lt_split {x y : Model} (h : x < y) :
    x.1 < y.1 ∨ (x.1 = y.1 ∧ ∃ pre w w' suf suf', listOf x = pre ++ w :: suf ∧
      listOf y = pre ++ w' :: suf' ∧
      (w.length < w'.length ∨ (w.length = w'.length ∧ ∃ p a a' s s',
        w = p ++ a :: s ∧ w' = p ++ a' :: s' ∧ a < a'))) := by
  rcases Sigma.Lex.lt_def.mp h with hlen | ⟨heq, htail⟩
  · exact Or.inl hlen
  · right
    obtain ⟨n, t⟩ := x
    obtain ⟨m, t'⟩ := y
    change n = m at heq
    subst m
    refine ⟨rfl, ?_⟩
    obtain ⟨p, a, a', s, s', e1, e2, haa⟩ := tuple_lt_split t t' htail
    refine ⟨p.map (fun w => tupleList w.2), tupleList a.2, tupleList a'.2,
      s.map (fun w => tupleList w.2), s'.map (fun w => tupleList w.2), ?_, ?_, ?_⟩
    · simp [listOf, e1]
    · simp [listOf, e2]
    · rcases Sigma.Lex.lt_def.mp haa with hl | ⟨hq, ht⟩
      · left
        rw [tupleList_length, tupleList_length]
        exact hl
      · right
        obtain ⟨k, u⟩ := a
        obtain ⟨k', u'⟩ := a'
        change k = k' at hq
        subst k'
        refine ⟨by rw [tupleList_length, tupleList_length], ?_⟩
        exact tuple_lt_split u u' ht

end OrderLemmas

end OrdinalPartition

end

section

namespace OrdinalPartition

section CodePaths

variable {ν : ℕ → ℕ}

theorem nxt_image_Ico (hν : StrictMono ν) (a k t : ℕ) (ht : t < k) :
    nxt ((Finset.Ico a (a + k + 1)).image ν) (ν (a + t)) = ν (a + t + 1) := by
  have hsup := sup_image_Ico hν a k
  have hlt : ν (a + t) < ((Finset.Ico a (a + k + 1)).image ν).sup id := by
    rw [hsup]; exact hν (by omega)
  obtain ⟨h1, h2, h3⟩ := nxt_spec hlt
  apply le_antisymm
  · rcases h3 (ν (a + t + 1)) (Finset.mem_image.mpr
      ⟨a + t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩) with h | h
    · exact absurd h (not_le.mpr (hν (by omega)))
    · exact h
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h1
    rw [← he] at h2 ⊢
    have := hν.lt_iff_lt.mp h2
    exact hν.monotone (by omega)

/-- The path of parameters of a code. -/
def pathOf (ws : List (List ℕ)) : List ℕ :=
  ws.length :: (ws.flatMap (fun w => w.length :: w) ++ [0])

/-- The canonical state is inside the word number `i` of a block. -/
def InW (ν : ℕ → ℕ) (b r i s l t : ℕ) (c : TS) : Prop :=
  c.root = some ((Finset.Ico b (b + r + 2)).image ν) ∧ c.words.length + 1 = ν (b + i) ∧
    c.hdr = some ((Finset.Ico s (s + l + 2)).image ν) ∧ c.cur.length = ν (s + t)

theorem inW_digit (hν : StrictMono ν) {b r i s l t : ℕ} {c : TS} (h : InW ν b r i s l t c)
    (ht : t < l) (x b' : ℕ) : InW ν b r i s l (t + 1) (cell ν c x b').1 := by
  obtain ⟨r0, ws, hd, cur⟩ := c
  obtain ⟨hr, hw, hh, hc⟩ := h
  simp only at hr hw hh hc
  subst hr hh
  have hsupQ : ((Finset.Ico s (s + l + 2)).image ν).sup id = ν (s + l + 1) :=
    sup_image_Ico hν s (l + 1)
  have hn : nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length = ν (s + t + 1) := by
    rw [hc]; exact nxt_image_Ico hν s (l + 1) t (by omega)
  have h1 : nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length <
      ((Finset.Ico s (s + l + 2)).image ν).sup id := by
    rw [hn, hsupQ]; exact hν (by omega)
  rw [cell_K2 ν _ ws _ cur x b' h1]
  refine ⟨rfl, hw, rfl, ?_⟩
  simp only [List.length_append, dg_length]
  rw [hn, show s + (t + 1) = s + t + 1 from by omega]
  have : cur.length < ν (s + t + 1) := by rw [hc]; exact hν (by omega)
  omega

theorem inW_word (hν : StrictMono ν) {b r i s l : ℕ} {c : TS} (h : InW ν b r i s l l c)
    (hi : i < r) (x b' : ℕ) : ∃ s', InW ν b r (i + 1) s' x 0 (cell ν c x b').1 := by
  obtain ⟨r0, ws, hd, cur⟩ := c
  obtain ⟨hr, hw, hh, hc⟩ := h
  simp only at hr hw hh hc
  subst hr hh
  have hsupQ : ((Finset.Ico s (s + l + 2)).image ν).sup id = ν (s + l + 1) :=
    sup_image_Ico hν s (l + 1)
  have hsupP : ((Finset.Ico b (b + r + 2)).image ν).sup id = ν (b + r + 1) :=
    sup_image_Ico hν b (r + 1)
  have hn : nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length = ν (s + l + 1) := by
    rw [hc]; exact nxt_image_Ico hν s (l + 1) l (by omega)
  have h1 : ¬ nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length <
      ((Finset.Ico s (s + l + 2)).image ν).sup id := by
    rw [hn, hsupQ]; exact lt_irrefl _
  have hp : nxt ((Finset.Ico b (b + r + 2)).image ν) (ws.length + 1) = ν (b + i + 1) := by
    rw [hw]; exact nxt_image_Ico hν b (r + 1) i (by omega)
  have h2 : nxt ((Finset.Ico b (b + r + 2)).image ν) (ws.length + 1) <
      ((Finset.Ico b (b + r + 2)).image ν).sup id := by
    rw [hp, hsupP]; exact hν (by omega)
  rw [cell_K1 ν _ ws _ cur x b' h1 h2]
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · have hlt : ws.length + 1 < ν (b + i + 1) := by rw [hw]; exact hν (by omega)
    simp only [List.length_append, fillWords_length, List.length_singleton]
    rw [hp, show b + (i + 1) = b + i + 1 from by omega]
    omega
  · simp only [dg_length, Nat.add_zero]

theorem inW_last (hν : StrictMono ν) {b r s l : ℕ} {c : TS} (h : InW ν b r r s l l c)
    (x b' : ℕ) : (cell ν c x b').1.hdr = none := by
  obtain ⟨r0, ws, hd, cur⟩ := c
  obtain ⟨hr, hw, hh, hc⟩ := h
  simp only at hr hw hh hc
  subst hr hh
  have hsupQ : ((Finset.Ico s (s + l + 2)).image ν).sup id = ν (s + l + 1) :=
    sup_image_Ico hν s (l + 1)
  have hsupP : ((Finset.Ico b (b + r + 2)).image ν).sup id = ν (b + r + 1) :=
    sup_image_Ico hν b (r + 1)
  have hn : nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length = ν (s + l + 1) := by
    rw [hc]; exact nxt_image_Ico hν s (l + 1) l (by omega)
  have h1 : ¬ nxt ((Finset.Ico s (s + l + 2)).image ν) cur.length <
      ((Finset.Ico s (s + l + 2)).image ν).sup id := by
    rw [hn, hsupQ]; exact lt_irrefl _
  have hp : nxt ((Finset.Ico b (b + r + 2)).image ν) (ws.length + 1) = ν (b + r + 1) := by
    rw [hw]; exact nxt_image_Ico hν b (r + 1) r (by omega)
  have h2 : ¬ nxt ((Finset.Ico b (b + r + 2)).image ν) (ws.length + 1) <
      ((Finset.Ico b (b + r + 2)).image ν).sup id := by
    rw [hp, hsupP]; exact lt_irrefl _
  rw [cell_K3 ν _ ws _ cur x b' h1 h2]

theorem inW_root (hpos : ∀ i, 0 < ν i) (r b : ℕ) :
    InW ν b r 0 (fillEnd ν (b + r + 2) (ν b - 1)) 0 0 (cell ν {} r b).1 := by
  rw [cell_K0]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · have := hpos b
    simp only [fillWords_length, Nat.add_zero]
    omega
  · simp only [dg_length, Nat.add_zero]

/-- The rest of the path is what the canonical state expects. -/
def GoodAt (ν : ℕ → ℕ) (b r : ℕ) (c : TS) (rest : List ℕ) : Prop :=
  ∃ (i s l t : ℕ) (zs : List ℕ) (rw : List (List ℕ)), InW ν b r i s l t c ∧
    zs.length + t = l ∧ rw.length + i = r ∧
    rest = zs ++ (rw.flatMap (fun w => w.length :: w) ++ [0])

theorem GoodAt.hdr_ne {b r : ℕ} {c : TS} {rest : List ℕ} (h : GoodAt ν b r c rest) :
    c.hdr ≠ none := by
  obtain ⟨i, s, l, t, zs, rw, hin, -⟩ := h
  rw [hin.2.2.1]
  simp

theorem good_step (hν : StrictMono ν) {b r : ℕ} {c : TS} {x : ℕ} {rest : List ℕ}
    (h : GoodAt ν b r c (x :: rest)) (b' : ℕ) :
    (rest ≠ [] ∧ GoodAt ν b r (cell ν c x b').1 rest) ∨
      (rest = [] ∧ x = 0 ∧ (cell ν c x b').1.hdr = none) := by
  obtain ⟨i, s, l, t, zs, rw, hin, hz, hr, hrest⟩ := h
  cases zs with
  | cons z zs =>
    simp only [List.cons_append, List.cons.injEq] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    left
    simp only [List.length_cons] at hz
    refine ⟨by simp, i, s, l, t + 1, zs, rw, inW_digit hν hin (by omega) _ _, by omega, hr, rfl⟩
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at hz
    subst hz
    cases rw with
    | cons w rw =>
      simp only [List.nil_append, List.flatMap_cons, List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      left
      simp only [List.length_cons] at hr
      obtain ⟨s', hs'⟩ := inW_word hν hin (show i < r by omega) w.length b'
      exact ⟨by simp, i + 1, s', w.length, 0, w, rw, hs', by simp, by omega,
        by simp [List.append_assoc]⟩
    | nil =>
      simp only [List.nil_append, List.flatMap_nil, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      right
      simp only [List.length_nil, Nat.zero_add] at hr
      subst hr
      exact ⟨rfl, rfl, inW_last hν hin _ _⟩

variable (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i)

theorem pathOf_length_pos (ws : List (List ℕ)) : 2 ≤ (pathOf ws).length := by
  simp [pathOf]

include hν hpos in
theorem good_path (ws : List (List ℕ)) : ∀ k, 1 ≤ k → k < (pathOf ws).length →
    GoodAt ν (bsAt ν (pathOf ws) 0) ws.length (stAt ν (pathOf ws) k) ((pathOf ws).drop k) := by
  have hL := pathOf_length_pos ws
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [stAt_succ _ (by omega), stAt_zero]
      have h0 : (pathOf ws).getD 0 0 = ws.length := rfl
      rw [h0]
      refine ⟨0, _, 0, 0, [], ws, inW_root hpos _ _, rfl, by simp, ?_⟩
      simp [pathOf]
    · have h1 := ih hkpos (by omega)
      have hdrop : (pathOf ws).drop k = (pathOf ws).getD k 0 :: (pathOf ws).drop (k + 1) := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.drop_eq_getElem_cons (by omega)
      rw [hdrop] at h1
      rcases good_step hν h1 (bsAt ν (pathOf ws) k) with ⟨-, h2⟩ | ⟨h2, -, -⟩
      · rw [stAt_succ _ (by omega)]
        exact h2
      · have : ((pathOf ws).drop (k + 1)).length = 0 := by rw [h2]; rfl
        rw [List.length_drop] at this
        omega

include hν hpos in
/-- The path of a code is a valid canonical path. -/
theorem vpath_pathOf (ws : List (List ℕ)) : VPath ν (pathOf ws) := by
  have hL := pathOf_length_pos ws
  refine ⟨by simp [pathOf], fun k hk1 hk => (good_path hν hpos ws k hk1 hk).hdr_ne, ?_⟩
  have h1 := good_path hν hpos ws ((pathOf ws).length - 1) (by omega) (by omega)
  have hdrop : (pathOf ws).drop ((pathOf ws).length - 1) =
      (pathOf ws).getD ((pathOf ws).length - 1) 0 :: (pathOf ws).drop ((pathOf ws).length - 1 + 1)
        := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.drop_eq_getElem_cons (by omega)
  rw [hdrop] at h1
  rcases good_step hν h1 (bsAt ν (pathOf ws) ((pathOf ws).length - 1)) with ⟨h2, -⟩ | ⟨-, -, h2⟩
  · exfalso
    apply h2
    apply List.drop_eq_nil_of_le
    omega
  · rw [← stAt_succ _ (by omega)] at h2
    have : (pathOf ws).length - 1 + 1 = (pathOf ws).length := by omega
    rw [this] at h2
    exact h2

end CodePaths

end OrdinalPartition

end

section

namespace OrdinalPartition

section Fitting

variable {ν : ℕ → ℕ}

/-- The final list of words `F` extends the canonical state `c`. -/
def Fits (c : TS) (F : List (List ℕ)) : Prop :=
  ∃ rest, F = c.words ++ rest ∧
    ∀ Q, c.hdr = some Q → ∃ u rest', rest = u :: rest' ∧ c.cur <+: u ∧ u.length = Q.sup id

theorem fits_cell (c : TS) (hwf : c.WF) (P : Finset ℕ) (hr : c.root = some P) (x b : ℕ)
    {F : List (List ℕ)} (h : Fits (cell ν c x b).1 F) : Fits c F := by
  obtain ⟨r, ws, hd, cur⟩ := c
  simp only at hr
  subst hr
  cases hd with
  | none => simpa [cell] using h
  | some Q =>
    obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : ws.length + 1 ∈ P ∧ ws.length + 1 < P.sup id ∧
        cur.length ∈ Q ∧ cur.length < Q.sup id := hwf
    by_cases h1 : nxt Q cur.length < Q.sup id
    · rw [cell_K2 ν P ws Q cur x b h1] at h
      obtain ⟨rest, hF, hQ⟩ := h
      obtain ⟨u, rest', hrest, hpre, hlen⟩ := hQ Q rfl
      refine ⟨rest, hF, fun Q' hQ' => ?_⟩
      cases hQ'
      exact ⟨u, rest', hrest, (List.prefix_append _ _).trans hpre, hlen⟩
    · by_cases h2 : nxt P (ws.length + 1) < P.sup id
      · rw [cell_K1 ν P ws Q cur x b h1 h2] at h
        obtain ⟨rest, hF, -⟩ := h
        simp only [List.append_assoc, List.singleton_append] at hF
        refine ⟨_, hF, fun Q' hQ' => ?_⟩
        cases hQ'
        refine ⟨_, _, rfl, List.prefix_append _ _, ?_⟩
        simp only [List.length_append, dg_length]
        omega
      · rw [cell_K3 ν P ws Q cur x b h1 h2] at h
        obtain ⟨rest, hF, -⟩ := h
        simp only [List.append_assoc, List.singleton_append] at hF
        refine ⟨_, hF, fun Q' hQ' => ?_⟩
        cases hQ'
        refine ⟨_, _, rfl, List.prefix_append _ _, ?_⟩
        simp only [List.length_append, dg_length]
        omega

variable (hν : StrictMono ν) (hpos : ∀ i, 0 < ν i)

include hν hpos in
theorem fits_path {L : List ℕ} (hV : VPath ν L) : ∀ d k, k + d = L.length → 1 ≤ k →
    Fits (stAt ν L k) (stAt ν L L.length).words := by
  intro d
  induction d with
  | zero =>
    intro k hk hk1
    have : k = L.length := by omega
    subst this
    refine ⟨[], by simp, fun Q hQ => ?_⟩
    rw [hV.fin] at hQ
    cases hQ
  | succ d ih =>
    intro k hk hk1
    have h1 := ih (k + 1) (by omega) (by omega)
    rw [stAt_succ L (by omega)] at h1
    have hroot : (stAt ν L k).root = some _ :=
      (stAt_root L k hk1 (by omega)).trans (stAt_root_one L (by omega))
    exact fits_cell _ (stAt_wf hν hpos L k (by omega)) _ hroot _ _ h1

theorem dg_succ' (ν : ℕ → ℕ) (j k : ℕ) : dg ν j (k + 1) = ν j :: dg ν (j + 1) k := by
  have := dg_add ν j 1 k
  rw [Nat.add_comm 1 k] at this
  rw [this]
  simp [dg]

include hν hpos in
/-- The length of the canonical tree of a path. -/
theorem final_length {L : List ℕ} (hV : VPath ν L) {P : Finset ℕ}
    (hP : (stAt ν L 1).root = some P) : (stAt ν L L.length).words.length = P.sup id := by
  have hL := hV.two_le
  have hwf := stAt_wf hν hpos L L.length le_rfl
  have hroot : (stAt ν L L.length).root = some P :=
    (stAt_root L L.length (by omega) le_rfl).trans hP
  unfold TS.WF at hwf
  rw [hroot, hV.fin] at hwf
  exact hwf

include hν hpos in
/-- Two valid paths that first differ at a smaller parameter give a smaller canonical tree. -/
theorem canon_lt_of_split {L L' : List ℕ} (hV : VPath ν L) (hV' : VPath ν L')
    {common : List ℕ} {x x' : ℕ} {rest rest' : List ℕ} (hL : L = common ++ x :: rest)
    (hL' : L' = common ++ x' :: rest') (hc : common ≠ []) (hx : x < x')
    (hend : rest = [] → x = 0) (hend' : rest' = [] → x' = 0) :
    ofWords (stAt ν L L.length).words < ofWords (stAt ν L' L'.length).words := by
  have hk1 : 1 ≤ common.length := List.length_pos_iff.mpr hc
  have hkL : common.length < L.length := by rw [hL]; simp
  have hkL' : common.length < L'.length := by rw [hL']; simp
  have htake : L.take common.length = common := by rw [hL]; simp
  have htake' : L'.take common.length = common := by rw [hL']; simp
  have hget : L.getD common.length 0 = x := by rw [hL]; simp
  have hget' : L'.getD common.length 0 = x' := by rw [hL']; simp
  have hst : stAt ν L' common.length = stAt ν L common.length := by
    simp only [stAt, htake, htake']
  have hb : bsAt ν L common.length < bsAt ν L' common.length := by
    simp only [bsAt, htake, htake', hget, hget', bs]
    have := en_strictMono ν (Nat.pair_lt_pair_right (cd common) hx)
    omega
  obtain ⟨P, hP⟩ : ∃ P, (stAt ν L 1).root = some P := ⟨_, stAt_root_one L (by omega)⟩
  have hroot : (stAt ν L common.length).root = some P :=
    (stAt_root L _ hk1 (by omega)).trans hP
  have hroot1 : (stAt ν L' 1).root = (stAt ν L 1).root := by
    rw [← stAt_root L' _ hk1 (by omega), hst, stAt_root L _ hk1 (by omega)]
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.mp (hV.inw _ (by omega) hkL)
  have hwf := stAt_wf hν hpos L common.length (by omega)
  have hF := fits_path hν hpos hV (L.length - (common.length + 1)) (common.length + 1)
    (by omega) (by omega)
  have hF' := fits_path hν hpos hV' (L'.length - (common.length + 1)) (common.length + 1)
    (by omega) (by omega)
  have hlenF := final_length hν hpos hV hP
  have hlenF' := final_length hν hpos hV' (hroot1.trans hP)
  have hinw := hV.inw (common.length + 1) (by omega)
  have hinw' := hV'.inw (common.length + 1) (by omega)
  rw [stAt_succ L hkL] at hF hinw
  rw [stAt_succ L' hkL', hst] at hF' hinw'
  rw [hget] at hF hinw
  rw [hget'] at hF' hinw'
  generalize bsAt ν L common.length = b1 at hb hF hinw
  generalize bsAt ν L' common.length = b1' at hb hF' hinw'
  generalize (stAt ν L L.length).words = F at hF hlenF ⊢
  generalize (stAt ν L' L'.length).words = F' at hF' hlenF' ⊢
  rcases hc0 : stAt ν L common.length with ⟨r0, ws, hd, cur⟩
  rw [hc0] at hroot hQ hwf hF hF' hinw hinw'
  simp only at hroot hQ
  subst hroot hQ
  obtain ⟨hwP, hwlt, hcQm, hcQ⟩ : ws.length + 1 ∈ P ∧ ws.length + 1 < P.sup id ∧
      cur.length ∈ Q ∧ cur.length < Q.sup id := hwf
  obtain ⟨hn1, hn2, hn3⟩ := nxt_spec hcQ
  have hνb : ν b1 < ν b1' := hν hb
  have key : ∀ (u u' : List ℕ) (R R' : List (List ℕ)) (t t' : List ℕ),
      F = ws ++ u :: R → F' = ws ++ u' :: R' → (cur ++ ν b1 :: t) <+: u →
      (cur ++ ν b1' :: t') <+: u' → u.length = u'.length → ofWords F < ofWords F' := by
    intro u u' R R' t t' e1 e2 hp hp' hl
    obtain ⟨z, rfl⟩ := hp
    obtain ⟨z', rfl⟩ := hp'
    rw [e1, e2]
    apply ofWords_lt_of_split
    · simp only [List.append_assoc, List.cons_append] at hl ⊢
      exact wordOfList_lt_of_split hνb hl
    · rw [← e1, ← e2, hlenF, hlenF']
  by_cases h1 : nxt Q cur.length < Q.sup id
  · rw [cell_K2 ν _ ws Q cur x b1 h1] at hF
    rw [cell_K2 ν _ ws Q cur x' b1' h1] at hF'
    obtain ⟨rest1, e1, hq1⟩ := hF
    obtain ⟨u, R, rfl, hp, hl⟩ := hq1 Q rfl
    obtain ⟨rest1', e1', hq1'⟩ := hF'
    obtain ⟨u', R', rfl, hp', hl'⟩ := hq1' Q rfl
    obtain ⟨d, hd⟩ : ∃ d, nxt Q cur.length - cur.length = d + 1 :=
      ⟨nxt Q cur.length - cur.length - 1, by omega⟩
    rw [hd, dg_succ'] at hp hp'
    exact key u u' R R' _ _ e1 e1' hp hp' (hl.trans hl'.symm)
  · by_cases h2 : nxt P (ws.length + 1) < P.sup id
    · rw [cell_K1 ν _ ws Q cur x b1 h1 h2] at hF
      rw [cell_K1 ν _ ws Q cur x' b1' h1 h2] at hF'
      obtain ⟨rest1, e1, -⟩ := hF
      obtain ⟨rest1', e1', -⟩ := hF'
      simp only [List.append_assoc, List.singleton_append] at e1 e1'
      obtain ⟨d, hd⟩ : ∃ d, Q.sup id - cur.length = d + 1 :=
        ⟨Q.sup id - cur.length - 1, by omega⟩
      rw [hd, dg_succ'] at e1 e1'
      exact key _ _ _ _ _ _ e1 e1' List.prefix_rfl List.prefix_rfl (by simp)
    · exfalso
      have hh : (cell ν ⟨some P, ws, some Q, cur⟩ x b1).1.hdr = none := by
        rw [cell_K3 ν _ ws Q cur x b1 h1 h2]
      have hh' : (cell ν ⟨some P, ws, some Q, cur⟩ x' b1').1.hdr = none := by
        rw [cell_K3 ν _ ws Q cur x' b1' h1 h2]
      have e1 : common.length + 1 = L.length := by
        by_contra hne
        exact hinw (by omega) hh
      have e1' : common.length + 1 = L'.length := by
        by_contra hne
        exact hinw' (by omega) hh'
      have hr : rest = [] := by
        simpa [hL] using e1
      have hr' : rest' = [] := by
        simpa [hL'] using e1'
      have := hend hr
      have := hend' hr'
      omega

/-- The canonical tree of a code. -/
def canonTree (ν : ℕ → ℕ) (ws : List (List ℕ)) : Model :=
  ofWords (stAt ν (pathOf ws) (pathOf ws).length).words

theorem bs_nil_lt (ν : ℕ → ℕ) {r r' : ℕ} (h : r < r') : bs ν [] r < bs ν [] r' := by
  simp only [bs, cd_nil]
  have := en_strictMono ν (Nat.pair_lt_pair_right 0 h)
  omega

include hν hpos in
theorem canonTree_length (ws : List (List ℕ)) :
    (stAt ν (pathOf ws) (pathOf ws).length).words.length =
      ν (bs ν [] ws.length + ws.length + 1) := by
  have hL := pathOf_length_pos ws
  rw [final_length hν hpos (vpath_pathOf hν hpos ws) (stAt_root_one _ (by omega))]
  exact sup_image_Ico hν _ (ws.length + 1)

include hν hpos in
theorem canonTree_lt_of_length {ws ws' : List (List ℕ)} (h : ws.length < ws'.length) :
    canonTree ν ws < canonTree ν ws' := by
  apply ofWords_lt_of_length
  rw [canonTree_length hν hpos, canonTree_length hν hpos]
  have := bs_nil_lt ν h
  exact hν (by omega)

theorem pathOf_split (pre : List (List ℕ)) (w : List ℕ) (suf : List (List ℕ)) (n : ℕ) :
    n :: ((pre ++ w :: suf).flatMap (fun w => w.length :: w) ++ [0]) =
      (n :: pre.flatMap (fun w => w.length :: w)) ++
        w.length :: (w ++ (suf.flatMap (fun w => w.length :: w) ++ [0])) := by
  simp [List.flatMap_append]

theorem pathOf_split' (pre : List (List ℕ)) (p : List ℕ) (a : ℕ) (s : List ℕ)
    (suf : List (List ℕ)) (n : ℕ) :
    n :: ((pre ++ (p ++ a :: s) :: suf).flatMap (fun w => w.length :: w) ++ [0]) =
      (n :: (pre.flatMap (fun w => w.length :: w) ++ (p ++ a :: s).length :: p)) ++
        a :: (s ++ (suf.flatMap (fun w => w.length :: w) ++ [0])) := by
  simp [List.flatMap_append]

include hν hpos in
/-- The canonical trees form an order copy of the model. -/
theorem canonTree_strictMono : StrictMono (fun x : Model => canonTree ν (listOf x)) := by
  intro x y hxy
  rcases model_lt_split hxy with hlen | ⟨heq, pre, w, w', suf, suf', e1, e2, hw⟩
  · exact canonTree_lt_of_length hν hpos (by rw [listOf_length, listOf_length]; exact hlen)
  · have hlen : (listOf x).length = (listOf y).length := by
      rw [listOf_length, listOf_length, heq]
    change ofWords _ < ofWords _
    generalize listOf x = ws at e1 hlen ⊢
    generalize listOf y = ws' at e2 hlen ⊢
    have hp : pathOf ws = ws.length :: ((pre ++ w :: suf).flatMap (fun w => w.length :: w) ++ [0])
      := by
      rw [pathOf, ← e1]
    have hp' : pathOf ws' =
        ws.length :: ((pre ++ w' :: suf').flatMap (fun w => w.length :: w) ++ [0]) := by
      rw [pathOf, ← e2, hlen]
    rcases hw with hw | ⟨hw, p, a, a', s, s', rfl, rfl, haa⟩
    · exact canon_lt_of_split hν hpos (vpath_pathOf hν hpos ws) (vpath_pathOf hν hpos ws')
        (hp.trans (pathOf_split pre w suf _)) (hp'.trans (pathOf_split pre w' suf' _))
        (by simp) hw (by simp) (by simp)
    · have hp2 := hp'.trans (pathOf_split' pre p a' s' suf' _)
      rw [← hw] at hp2
      exact canon_lt_of_split hν hpos (vpath_pathOf hν hpos ws) (vpath_pathOf hν hpos ws')
        (hp.trans (pathOf_split' pre p a s suf _)) hp2
        (by simp) haa (by simp) (by simp)

include hν hpos in
theorem mergeCtx_codes {ws ws' : List (List ℕ)} (h : ws.length < ws'.length) :
    MergeCtx ν (pathOf ws) (pathOf ws') := by
  refine ⟨vpath_pathOf hν hpos ws, vpath_pathOf hν hpos ws', ?_, ?_⟩
  · intro a j _ _ he
    simp only [adr] at he
    have h0 := cd_injective he
    have h1 : ((pathOf ws).take (a + 1)).head? = some ws.length := by simp [pathOf]
    have h2 : ((pathOf ws').take (j + 1)).head? = some ws'.length := by simp [pathOf]
    rw [h0, h2] at h1
    simp at h1
    omega
  · have e1 : (pathOf ws).take (0 + 1) = [] ++ [ws.length] := by simp [pathOf]
    have e2 : (pathOf ws').take (0 + 1) = [] ++ [ws'.length] := by simp [pathOf]
    simp only [adr]
    rw [e1, e2]
    exact cd_snoc_lt_snoc [] h

end Fitting

section RedTheorem

variable {adj : Model → Model → Bool} {al : ℕ → Hist → Set ℕ} {ν : ℕ → ℕ}

/-- When the builder wins every level play, canonical trees of different sizes are not
adjacent. -/
theorem red_pairs (su : Setup adj al ν)
    (hal : ∀ (j : ℕ) (h' : Hist) (a : ℕ), a ≤ 2 * j + 4 → a ∈ al j h')
    (hwin : ∀ (j : ℕ) (h : Hist) (c : Bool), Lev adj al ν j h → (stOf adj h).kind = .done c →
      c = false)
    {ws ws' : List (List ℕ)} (h : ws.length < ws'.length) :
    adj (canonTree ν ws) (canonTree ν ws') = false := by
  obtain ⟨j, h', hl, hk⟩ := merge_play su hal (mergeCtx_codes su.mono su.pos h)
  exact hwin j h' _ hl hk

end RedTheorem

end OrdinalPartition

end

section

namespace OrdinalPartition

open Ordinal

/-- The builder-wins branch: a full independent copy of the model. -/
theorem independentCopy_of_builder_wins (G : SimpleGraph Model) (hG : G.CliqueFree 3)
    (adj : Model → Model → Bool) (hadj : ∀ a b, adj a b = true ↔ G.Adj a b) {ν : ℕ → ℕ}
    (su : Setup adj (fun j _ => Set.Iic (2 * j + 4)) ν)
    (hwin : ∀ (j : ℕ) (h : Hist) (c : Bool), Lev adj (fun j _ => Set.Iic (2 * j + 4)) ν j h →
      (stOf adj h).kind = .done c → c = false) :
    IndependentCopy G := by
  have hmono := canonTree_strictMono su.mono su.pos
  let e : Model ↪o Model := OrderEmbedding.ofStrictMono _ hmono
  have hS : typeLT (Set.range e) = target := by
    rw [← type_model]
    exact e.orderIso.symm.toRelIsoLT.ordinalType_congr
  apply independentCopy_of_independent_global_pairs G hG (Set.range e) hS
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hAdj
  have hlen : ∀ x : Model, (e x).1 =
      ν (bs ν [] (listOf x).length + (listOf x).length + 1) := fun x =>
    canonTree_length su.mono su.pos (listOf x)
  have hne' : (listOf a).length ≠ (listOf b).length := by
    intro heq
    apply hne
    rw [hlen a, hlen b, heq]
  have hal : ∀ (j : ℕ) (h' : Hist) (x : ℕ), x ≤ 2 * j + 4 →
      x ∈ (fun (j : ℕ) (_ : Hist) => Set.Iic (2 * j + 4)) j h' := fun j _ x hx => hx
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · have := red_pairs su hal hwin hlt
    have h2 : adj (e a) (e b) = true := (hadj _ _).mpr hAdj
    rw [show e a = canonTree ν (listOf a) from rfl, show e b = canonTree ν (listOf b) from rfl]
      at h2
    rw [this] at h2
    cases h2
  · have := red_pairs su hal hwin hlt
    have h2 : adj (e b) (e a) = true := (hadj _ _).mpr hAdj.symm
    rw [show e a = canonTree ν (listOf a) from rfl, show e b = canonTree ν (listOf b) from rfl]
      at h2
    rw [this] at h2
    cases h2

end OrdinalPartition

end

section

namespace OrdinalPartition

open Ordinal

/-- A winning strategy of the architect produces three pairwise adjacent vertices. -/
theorem blue_triangle {adj : Model → Model → Bool} {σ : Hist → ℕ} {ν : ℕ → ℕ}
    (bs : BSetup adj σ ν) : ∃ a b c : Model, adj a b = true ∧ adj a c = true ∧ adj b c = true := by
  rcases Nat.even_or_odd' (σ []) with ⟨d, hd | hd⟩
  · rcases Nat.eq_zero_or_pos d with h | h
    · exact blue_out0 bs (by omega)
    · exact blue_out bs d h hd.symm
  · rcases Nat.lt_or_ge d 1 with h | h
    · exact (blue_in0 bs (by omega)).elim
    · rcases Nat.lt_or_ge d 2 with h2 | h2
      · exact blue_in1 bs (by omega)
      · exact blue_inB bs d h2 (by omega)

/-- The partition property of the model with a triangle as the finite target. -/
theorem partitionProperty_model : PartitionProperty Model 3 := by
  classical
  intro G hG
  let adj : Model → Model → Bool := fun a b => decide (G.Adj a b)
  have hadj : ∀ a b, adj a b = true ↔ G.Adj a b := fun a b => by simp [adj]
  obtain ⟨H, hHK, hHinf, bound, hσ | hB⟩ :=
    hist_dichotomy (kindH adj) (Set.Ici 1) (Set.Ici_infinite 1)
  · obtain ⟨σ, hσ⟩ := hσ
    obtain ⟨ν, hν, hνH, hbd⟩ := exists_sparse (kind := kindH adj) (al := fun _ h => {σ h})
      (kindH_reg1 adj) (kindH_reg2 adj) (fun _ _ => Set.finite_singleton _) hHinf bound
    have su : Setup adj (fun _ h => {σ h}) ν :=
      ⟨fun _ _ _ _ => subset_rfl, hν, fun i => hHK (hνH i)⟩
    have bs : BSetup adj σ ν :=
      ⟨su, fun j h c hl hk => hσ h c (Lvl.run hνH hbd (fun _ _ a ha => ha) hl) hk⟩
    obtain ⟨a, b, c, hab, hac, hbc⟩ := blue_triangle bs
    exact (hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hadj a b).mp hab, (hadj a c).mp hac, (hadj b c).mp hbc⟩)).elim
  · obtain ⟨ν, hν, hνH, hbd⟩ := exists_sparse (kind := kindH adj)
      (al := fun j _ => Set.Iic (2 * j + 4)) (kindH_reg1 adj) (kindH_reg2 adj)
      (fun _ _ => Set.finite_Iic _) hHinf bound
    have su : Setup adj (fun j _ => Set.Iic (2 * j + 4)) ν :=
      ⟨fun j j' _ hjj' => Set.Iic_subset_Iic.mpr (by omega), hν, fun i => hHK (hνH i)⟩
    exact independentCopy_of_builder_wins G hG adj hadj su
      (fun j h c hl hk => hB h c (Lvl.run hνH hbd (fun _ _ _ _ => trivial) hl) hk)

end OrdinalPartition

end

@[expose] public section

namespace MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118Wanted

/-- **Ordinal partition relation.** For an ordinal $\alpha$ and a natural number $n$, the partition
relation $\alpha \to (\alpha, n)^2$ holds when every colouring of the pairs $x < y$ of ordinals
below $\alpha$ in red and blue has a red set of order type $\alpha$ or a blue set of size $n$:
either there is a strictly increasing map $f$ from the ordinals below $\alpha$ to the ordinals
below $\alpha$ such that the pair $\{f(x), f(y)\}$ is red for all $x < y < \alpha$, or there is a
set of $n$ ordinals below $\alpha$ all of whose pairs are blue. -/
def PartitionRel (α : Ordinal.{0}) (n : ℕ) : Prop :=
  ∀ c : Ordinal.{0} → Ordinal.{0} → Bool,
    (∃ f : Ordinal.{0} → Ordinal.{0}, StrictMonoOn f (Set.Iio α) ∧ (∀ x < α, f x < α) ∧
      ∀ x < α, ∀ y < α, x < y → c (f x) (f y) = true) ∨
    (∃ s : Finset Ordinal.{0}, s.card = n ∧ (∀ x ∈ s, x < α) ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → c x y = false)

/-- **Erdős Problem 118 for ordinals.** The statement that for every ordinal $\alpha$ satisfying
the partition relation $\alpha \to (\alpha, 3)^2$ and every natural number $n \ge 3$, the ordinal
$\alpha$ also satisfies $\alpha \to (\alpha, n)^2$. -/
def partitionOrdinalTriangleImpliesClique : Prop :=
  ∀ α : Ordinal.{0}, PartitionRel α 3 → ∀ n : ℕ, 3 ≤ n → PartitionRel α n

end MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118Wanted

end

namespace MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118Wanted

private theorem partitionRel_iff_graph (α : Ordinal.{0}) (n : ℕ) :
    PartitionRel α n ↔
      ∀ G : SimpleGraph α.ToType, G.CliqueFree n →
        ∃ g : α.ToType ↪o α.ToType, ∀ x y, ¬ G.Adj (g x) (g y) := by
  classical
  let e : Set.Iio α ≃o α.ToType := Ordinal.ToType.mk
  constructor
  · intro h G hG
    let c (x y : Ordinal.{0}) : Bool :=
      if hx : x < α then
        if hy : y < α then decide (¬ G.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩)) else true
      else true
    rcases h c with ⟨f, hf, hlt, hr⟩ | ⟨s, hs, hlt, hb⟩
    · let g (x : α.ToType) : α.ToType :=
        e ⟨f (e.symm x).val, hlt _ (e.symm x).property⟩
      have hg : StrictMono g := fun x y hxy ↦
        e.strictMono (hf (e.symm x).property (e.symm y).property (e.symm.strictMono hxy))
      have red {x y : α.ToType} (hxy : x < y) : ¬ G.Adj (g x) (g y) := by
        have h := hr _ (e.symm x).property _ (e.symm y).property (e.symm.strictMono hxy)
        simpa only [c, dite_eq_left (hlt _ (e.symm x).property),
          dite_eq_left (hlt _ (e.symm y).property), decide_eq_true_eq] using h
      refine ⟨OrderEmbedding.ofStrictMono g hg, fun x y ↦ ?_⟩
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact red hxy
      · exact G.loopless.irrefl _
      · exact fun hxy ↦ red hyx hxy.symm
    · let place : s ↪ α.ToType :=
        ⟨fun x ↦ e ⟨x.val, hlt _ x.property⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.Iio α ↦ x.val) (e.injective h))⟩
      refine False.elim (hG (s.attach.map place) ⟨?_, by simpa using hs⟩)
      intro a ha b hb' hab
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb'
      have ne : x.val ≠ y.val := fun hxy ↦ hab (congrArg place (Subtype.ext hxy))
      have blue {x y : s} (hxy : x.val < y.val) : G.Adj (place x) (place y) := by
        have h := hb _ x.property _ y.property hxy
        change G.Adj (e ⟨x.val, hlt _ x.property⟩) (e ⟨y.val, hlt _ y.property⟩)
        simpa [c, hlt _ x.property, hlt _ y.property] using h
      rcases lt_or_gt_of_ne ne with hxy | hyx
      · exact blue hxy
      · exact (blue hyx).symm
  · intro h c
    let G : SimpleGraph α.ToType := {
      Adj := fun x y ↦ x ≠ y ∧
        c (min (e.symm x).val (e.symm y).val) (max (e.symm x).val (e.symm y).val) = false
      symm := ⟨by
        intro x y hxy
        simpa only [ne_comm, min_comm, max_comm] using hxy⟩
      loopless := ⟨by simp⟩ }
    have blue {x y : Set.Iio α} (hxy : x.val < y.val) :
        G.Adj (e x) (e y) ↔ c x.val y.val = false := by
      have hne : e x ≠ e y := (e.strictMono hxy).ne
      simp [G, hne, min_eq_left hxy.le, max_eq_right hxy.le]
    by_cases hG : G.CliqueFree n
    · obtain ⟨g, hg⟩ := h G hG
      let f (x : Ordinal.{0}) :=
        if hx : x < α then (e.symm (g (e ⟨x, hx⟩))).val else x
      have hf (x : Ordinal.{0}) (hx : x < α) : f x = (e.symm (g (e ⟨x, hx⟩))).val :=
        dite_eq_left hx
      have flt : StrictMonoOn f (Set.Iio α) := by
        intro x hx y hy hxy
        rw [hf x hx, hf y hy]
        exact e.symm.strictMono (g.strictMono (e.strictMono hxy))
      refine Or.inl ⟨f, flt, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rw [hf x hx]
        exact (e.symm (g (e ⟨x, hx⟩))).property
      · have hc := hg (e ⟨x, hx⟩) (e ⟨y, hy⟩)
        rw [hf x hx, hf y hy]
        have hxy' : (⟨x, hx⟩ : Set.Iio α) < ⟨y, hy⟩ := hxy
        have hl := e.symm.strictMono (g.strictMono (e.strictMono hxy'))
        rw [← e.apply_symm_apply (g (e ⟨x, hx⟩)),
          ← e.apply_symm_apply (g (e ⟨y, hy⟩)), blue hl] at hc
        exact Bool.eq_true_of_not_eq_false hc
    · obtain ⟨s, hnot⟩ := Classical.not_forall.mp hG
      have hs := Classical.not_not.mp hnot
      let val : α.ToType ↪ Ordinal.{0} :=
        ⟨fun x ↦ (e.symm x).val, Subtype.val_injective.comp e.symm.injective⟩
      refine Or.inr ⟨s.map val, by simpa using hs.card_eq, ?_, ?_⟩
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact (e.symm a).property
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hab : a < b := e.symm.lt_iff_lt.mp hxy
        apply (blue (x := e.symm a) (y := e.symm b) hxy).mp
        simpa only [e.apply_symm_apply] using hs.isClique ha hb hab.ne

/--
**Erdős Problem 118 fails for ordinals.** There exist an ordinal $\alpha$ satisfying the partition
relation $\alpha \to (\alpha, 3)^2$ and a natural number $n \ge 3$ such that $\alpha$ does not
satisfy $\alpha \to (\alpha, n)^2$.

Schipperus and Darby independently answered the question in the negative. A concrete
counterexample is $\alpha = \omega^{\omega^2}$ with $n = 5$: Schipperus proved
$\omega^{\omega^\beta} \to (\omega^{\omega^\beta}, 3)^2$ when $\beta$ is a sum of two additively
indecomposable ordinals (here $\beta = 1 + 1$), and Larson proved
$\omega^{\omega^\beta} \not\to (\omega^{\omega^\beta}, 5)^2$ for every $\beta$ that is not
additively indecomposable.

Source: T. F. Bloom, Erdős Problems, Problem #118, https://www.erdosproblems.com/118 (status
DISPROVED); resolution: R. Schipperus, Countable partition ordinals, Ann. Pure Appl. Logic 161
(2010), 1195-1215; C. Darby, Negative partition relations for ordinals ω^{ω^α}, J. Combin. Theory
Ser. B 76 (1999), 205-222; J. A. Larson, An ordinal partition avoiding pentagrams, J. Symbolic Logic
65 (2000), 969-978, erdosproblems.com/118: answered no independently by Schipperus and Darby; for α
= ω^{ω²}: ω^{ω²} → (ω^{ω²}, 3)² (Schipperus: ω^{ω^β} → (ω^{ω^β}, 3)² when β is a sum of two
additively indecomposable ordinals) and ω^{ω²} ↛ (ω^{ω²}, 5)² (Larson, main theorem: ω^{ω^β} ↛
(ω^{ω^β}, 5)² for β not additively indecomposable; zbMATH 0967.03042); Hajnal-Larson, Handbook of
Set Theory, Chapter 2.9.
-/
public theorem partitionOrdinalTriangleImpliesClique_refuted :
    ¬ partitionOrdinalTriangleImpliesClique
    := by
  intro h
  have hThree : PartitionRel OrdinalPartition.target 3 :=
    (partitionRel_iff_graph _ _).2
      ((OrdinalPartition.partitionProperty_congr OrdinalPartition.modelIso 3).1
        OrdinalPartition.partitionProperty_model)
  have hFive : OrdinalPartition.PartitionProperty OrdinalPartition.Model 5 :=
    (OrdinalPartition.partitionProperty_congr OrdinalPartition.modelIso 5).2
      ((partitionRel_iff_graph _ _).1 (h _ hThree 5 (by decide)))
  exact OrdinalPartition.patternGraph_no_independentCopy
    (hFive OrdinalPartition.patternGraph (OrdinalPartition.markedPatternGraph_cliqueFree _ _ _))

end MathlibExt.Combinatorics.PartitionOrdinalTriangleCliqueErdosProblem118Wanted
