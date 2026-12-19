/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ColorEmit
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to cubical graph recognition

This module proves `satDec_polyManyOneRed_cubicalGraphRecognition`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open SimpleGraph

private abbrev Bits (ι : Type) := ι → ZMod 2

private noncomputable def unitBit {ι : Type} (i : ι) : Bits ι := by
  classical
  exact fun j => if j = i then 1 else 0

private theorem unitBit_apply {ι : Type} (i j : ι) [DecidableEq ι] :
    unitBit i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [unitBit, h]

private theorem unitBit_injective {ι : Type} : Function.Injective (unitBit (ι := ι)) := by
  classical
  intro i j h
  by_contra hn
  have hh := congrFun h i
  simp [unitBit_apply, hn] at hh

private theorem bit_add_self {ι : Type} (x : Bits ι) : x + x = 0 := by
  funext i
  change x i + x i = 0
  exact (show ∀ b : ZMod 2, b + b = 0 by decide) _

private theorem bit_add_cancel {ι : Type} (x y : Bits ι) : x + y + y = x := by
  rw [add_assoc, bit_add_self, add_zero]

private def Step {ι : Type} (x y : Bits ι) : Prop := ∃ i, y = x + unitBit i

private theorem Step.symm {ι : Type} {x y : Bits ι} (h : Step x y) : Step y x := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (bit_add_cancel _ _).symm⟩

private theorem boolBit_injective :
    Function.Injective (fun b : Bool => (b.toNat : ZMod 2)) := by decide

private theorem step_iff_adj {d : ℕ} {x y : Fin d → Bool} :
    Step (fun i => (x i).toNat) (fun i => (y i).toNat) ↔ (hypercubeGraph d).Adj x y := by
  rw [hypercubeGraph_adj]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have hi := congrFun h i
      intro he
      simp [he, unitBit_apply] at hi
    · by_contra hn
      have he : ((y j).toNat : ZMod 2) = (x j).toNat := by
        simpa only [Pi.add_apply, unitBit_apply, ite_eq_right hn, add_zero] using congrFun h j
      exact hj (boolBit_injective he.symm)
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, unitBit_apply, ↓reduceIte]
      exact (show ∀ a b : Bool, a ≠ b → (b.toNat : ZMod 2) = a.toNat + 1 by decide) _ _ hi
    · have he : x j = y j := not_ne_iff.mp (mt (hu j) hj)
      simp [he, unitBit_apply, hj]

private theorem step_iso {ι κ : Type} (e : ι ≃ κ) {x y : Bits ι} (h : Step x y) :
    Step (x ∘ e.symm) (y ∘ e.symm) := by
  classical
  obtain ⟨i, rfl⟩ := h
  refine ⟨e i, funext fun j => ?_⟩
  simp [Function.comp_def, unitBit_apply, ← e.symm_apply_eq]

private theorem bits_cube {ι : Type} [Fintype ι] (x : Bits ι) :
    ∃ b : Fin (Fintype.card ι) → Bool,
      (fun i => ((b i).toNat : ZMod 2)) = x ∘ (Fintype.equivFin ι).symm := by
  classical
  refine ⟨fun i => x ((Fintype.equivFin ι).symm i) = 1, ?_⟩
  funext i
  exact (show ∀ a : ZMod 2, ((decide (a = 1)).toNat : ZMod 2) = a by decide) _

private theorem bit_square {ι : Type} {x p w z : Bits ι} {a b : ι}
    (hp : p = x + unitBit a) (hw : w = x + unitBit b) (hab : a ≠ b)
    (hzx : z ≠ x) (hpz : Step p z) (hwz : Step w z) :
    z = x + unitBit a + unitBit b := by
  classical
  obtain ⟨c, hc⟩ := hpz
  obtain ⟨d, hd⟩ := hwz
  have hac : a ≠ c := by
    rintro rfl
    exact hzx (by rw [hc, hp, bit_add_cancel])
  have he : unitBit a + unitBit c = unitBit b + unitBit d := by
    apply add_left_cancel (a := x)
    rw [← add_assoc, ← add_assoc, ← hp, ← hw, ← hc, ← hd]
  have had : a = d := by
    by_contra hn
    have hi := congrFun he a
    simp [unitBit_apply, hab, hac, hn] at hi
  subst d
  have hcb : c = b := unitBit_injective
    (add_left_cancel (he.trans (add_comm _ _)))
  rw [hc, hp, hcb]

private theorem path_three {ι : Type} {x y z w : Bits ι}
    (h₁ : Step x y) (h₂ : Step y z) (h₃ : Step z w)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : x a ≠ w a) (hb : x b ≠ w b) (hc : x c ≠ w c) (hd : x d ≠ w d) :
    False := by
  classical
  obtain ⟨i, rfl⟩ := h₁
  obtain ⟨j, rfl⟩ := h₂
  obtain ⟨k, rfl⟩ := h₃
  have h (l : ι) (hl : x l ≠ (x + unitBit i + unitBit j + unitBit k) l) :
      l ∈ ({i, j, k} : Finset ι) := by
    by_contra hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hl (by simp [unitBit_apply, hm.1, hm.2.1, hm.2.2])
  have hs : ({a, b, c, d} : Finset ι) ⊆ {i, j, k} := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact h _ ha
    · exact h _ hb
    · exact h _ hc
    · exact h _ hd
  have hleft : ({a, b, c, d} : Finset ι).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hright : ({i, j, k} : Finset ι).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have := Finset.card_le_card hs
  omega

-- The fixed cube supplies three color directions. Each vertex gets its own tag coordinate
-- and a path to the far corner of the fixed cube. The two ports of an edge share an edge tag.
private inductive Node (V E : Type)
  | fixed (k : Fin 8)
  | vertex (v : V) (k : Fin 4)
  | anchor (e : E)
  | junction (e : E) (side selected : Bool)
  | port (e : E) (side : Bool)
  deriving DecidableEq

private def paletteEdges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
    (2, 6), (4, 5), (4, 6), (3, 7), (5, 7), (6, 7)]

private def vertexEdges {V E : Type} (v : V) : List (Node V E × Node V E) :=
  [(.fixed 0, .vertex v 0), (.vertex v 0, .vertex v 1), (.vertex v 1, .vertex v 2),
    (.vertex v 2, .vertex v 3), (.vertex v 3, .fixed 7)]

private def sideEdges {V E : Type} (p : E → Bool → V) (e : E) (b : Bool) :
    List (Node V E × Node V E) :=
  [(.vertex (p e b) 0, .junction e b false), (.anchor e, .junction e b false),
    (.vertex (p e b) 1, .junction e b true), (.junction e b false, .junction e b true),
    (.junction e b true, .port e b), (.anchor e, .port e b)]

private def edgeEdges {V E : Type} (p : E → Bool → V) (e : E) :
    List (Node V E × Node V E) :=
  (.fixed 0, .anchor e) :: (sideEdges p e false ++ sideEdges p e true)

private def puzzleEdges {V E : Type} (p : E → Bool → V) (vs : List V) (es : List E) :
    List (Node V E × Node V E) :=
  (paletteEdges.map fun (a, b) => (.fixed a, .fixed b)) ++
    vs.flatMap vertexEdges ++ es.flatMap (edgeEdges p)

private theorem extract_coloring {V E ι : Type} (p : E → Bool → V) (vs : List V) (es : List E)
    (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) {f : Node V E → Bits ι}
    (hinj : Function.Injective f)
    (hf : ∀ a b, (a, b) ∈ puzzleEdges p vs es → Step (f a) (f b)) :
    ∃ c : V → Fin 3, ∀ e, c (p e false) ≠ c (p e true) := by
  classical
  have fixed (a b : Fin 8) (h : (a, b) ∈ paletteEdges) :
      Step (f (.fixed a)) (f (.fixed b)) :=
    hf _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  have vertex (v : V) {a b : Node V E} (h : (a, b) ∈ vertexEdges v) : Step (f a) (f b) :=
    hf _ _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv v, h⟩)))
  have edge (e : E) {a b : Node V E} (h : (a, b) ∈ edgeEdges p e) : Step (f a) (f b) :=
    hf _ _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he e, h⟩))
  have side (e : E) (b : Bool) {a z : Node V E} (h : (a, z) ∈ sideEdges p e b) :
      Step (f a) (f z) := edge e (by cases b <;> simp [edgeEdges, h])
  let o := f (.fixed 0)
  obtain ⟨a, ha⟩ := fixed 0 1 (by decide)
  obtain ⟨b, hb⟩ := fixed 0 2 (by decide)
  obtain ⟨c, hc⟩ := fixed 0 4 (by decide)
  change f (.fixed 1) = o + unitBit a at ha
  change f (.fixed 2) = o + unitBit b at hb
  change f (.fixed 4) = o + unitBit c at hc
  have distinct {a₁ b₁ : Node V E} {i j : ι} (ha₁ : f a₁ = o + unitBit i)
      (hb₁ : f b₁ = o + unitBit j) (hn : a₁ ≠ b₁) : i ≠ j := by
    rintro rfl
    exact hn (hinj (ha₁.trans hb₁.symm))
  have neq {x y : Node V E} (h : x ≠ y) : f x ≠ f y := fun hh => h (hinj hh)
  have hab := distinct ha hb (by simp)
  have hac := distinct ha hc (by simp)
  have hbc := distinct hb hc (by simp)
  have h13 := fixed 1 3 (by decide)
  have h23 := fixed 2 3 (by decide)
  have h15 := fixed 1 5 (by decide)
  have h45 := fixed 4 5 (by decide)
  have h3 := bit_square ha hb hab (neq (by simp)) h13 h23
  have h5 := bit_square ha hc hac (neq (by simp)) h15 h45
  have h3' : f (.fixed 3) = f (.fixed 1) + unitBit b := by rw [ha, h3]
  have h5' : f (.fixed 5) = f (.fixed 1) + unitBit c := by rw [ha, h5]
  have h7 : f (.fixed 7) = o + unitBit a + unitBit b + unitBit c := by
    rw [bit_square h3' h5' hbc (neq (by simp)) (fixed 3 7 (by decide))
      (fixed 5 7 (by decide)), ha]
  choose t ht using fun v => vertex v (show (.fixed 0, .vertex v 0) ∈ vertexEdges v by
    simp [vertexEdges])
  choose s hs using fun v => vertex v (show (.vertex v 0, .vertex v 1) ∈ vertexEdges v by
    simp [vertexEdges])
  change ∀ v, f (.vertex v 0) = o + unitBit (t v) at ht
  have hpal (v : V) : s v = a ∨ s v = b ∨ s v = c := by
    by_contra hn
    simp only [not_or] at hn
    have hta := distinct (ht v) ha (by simp)
    have htb := distinct (ht v) hb (by simp)
    have htc := distinct (ht v) hc (by simp)
    have hts : t v ≠ s v := by
      intro h
      exact neq (show Node.vertex v 1 ≠ (.fixed 0 : Node V E) by simp)
        (by rw [hs, ht, ← h, bit_add_cancel])
    have hsa : a ≠ s v := Ne.symm hn.1
    have hsb : b ≠ s v := Ne.symm hn.2.1
    have hsc : c ≠ s v := Ne.symm hn.2.2
    have hA := vertex v (show (.vertex v 1, .vertex v 2) ∈ vertexEdges v by simp [vertexEdges])
    have hB := vertex v (show (.vertex v 2, .vertex v 3) ∈ vertexEdges v by simp [vertexEdges])
    have hC := vertex v (show (.vertex v 3, .fixed 7) ∈ vertexEdges v by simp [vertexEdges])
    apply path_three hA hB hC hab hac hta.symm hbc htb.symm htc.symm
    · simp [hs, ht, h7, unitBit_apply, hta.symm, hsa, hab, hac]
    · simp [hs, ht, h7, unitBit_apply, htb.symm, hsb, hab.symm, hbc]
    · simp [hs, ht, h7, unitBit_apply, htc.symm, hsc, hac.symm, hbc.symm]
    · simp [hs, ht, h7, unitBit_apply, hts, hta, htb, htc]
  let color (v : V) : Fin 3 := if s v = a then 0 else if s v = b then 1 else 2
  have color_dir {u v : V} (h : color u = color v) : s u = s v := by
    let dir (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
    have decode (w : V) : s w = dir (color w) := by
      rcases hpal w with hw | hw | hw
      · simp [dir, color, hw]
      · simp [dir, color, hw, hab.symm]
      · simp [dir, color, hw, hac.symm, hbc.symm]
    rw [decode u, decode v, h]
  refine ⟨color, fun e h => ?_⟩
  obtain ⟨r, hr⟩ := edge e (show (.fixed 0, .anchor e) ∈ edgeEdges p e by simp [edgeEdges])
  change f (.anchor e) = o + unitBit r at hr
  have port (k : Bool) : f (.port e k) = f (.anchor e) + unitBit (s (p e k)) := by
    let v := p e k
    have hm : f (.junction e k false) = o + unitBit (t v) + unitBit r :=
      bit_square (ht v) hr (distinct (ht v) hr (by simp)) (neq (by simp))
        (side e k (by simp [sideEdges, v])) (side e k (by simp [sideEdges]))
    have hmt : f (.junction e k false) = f (.vertex v 0) + unitBit r := by
      rw [ht, hm]
    have hma : f (.junction e k false) = f (.anchor e) + unitBit (t v) := by
      rw [hm, hr]
      abel
    have hrs : r ≠ s v := by
      rintro h
      rcases hpal v with hh | hh | hh
      · exact distinct hr ha (by simp) (h.trans hh)
      · exact distinct hr hb (by simp) (h.trans hh)
      · exact distinct hr hc (by simp) (h.trans hh)
    have hsel : f (.junction e k true) = f (.vertex v 0) + unitBit (s v) + unitBit r :=
      bit_square (hs v) hmt hrs.symm (neq (by simp))
        (side e k (by simp [sideEdges, v])) (side e k (by simp [sideEdges]))
    have hx : f (.junction e k true) = f (.anchor e) + unitBit (t v) + unitBit (s v) := by
      rw [hsel, ht, hr]
      abel
    obtain ⟨q, hq⟩ := side e k (show (.anchor e, .port e k) ∈ sideEdges p e k by
      simp [sideEdges])
    have htq : t v ≠ q := by
      rintro hh
      exact neq (show Node.junction e k false ≠ (.port e k : Node V E) by simp)
        (by rw [hma, hq, hh])
    have hz := bit_square hma hq htq (neq (by simp))
      (side e k (show (.junction e k false, .junction e k true) ∈ sideEdges p e k by
        simp [sideEdges]))
      (side e k (show (.junction e k true, .port e k) ∈ sideEdges p e k by
        simp [sideEdges])).symm
    have hh : q = s v := unitBit_injective (add_left_cancel (hz.symm.trans hx))
    rw [hq, hh]
  exact neq (show Node.port e false ≠ (.port e true : Node V E) by simp)
    (by rw [port, port, color_dir h])

private def fixedPattern (n : Fin 8) : Bits (Fin 3) :=
  fun i => (n.val.testBit i.val).toNat

private def onePattern (c : Fin 3) : Bits (Fin 3) :=
  fun i => if i = c then 1 else 0

private theorem onePattern_eq (c : Fin 3) : onePattern c = unitBit c := by
  funext i
  exact (unitBit_apply c i).symm

private def vertexPattern (c : Fin 3) (k : Fin 4) : Bits (Fin 3) :=
  if k = 0 then 0 else if k = 1 then onePattern c
  else if k = 2 then onePattern c + onePattern (c + 1) else fun _ => 1

private theorem fixedPattern_injective : Function.Injective fixedPattern := by decide

private theorem vertexPattern_injective (c : Fin 3) :
    Function.Injective (vertexPattern c) := by
  have h : ∀ (c : Fin 3) (j k : Fin 4), vertexPattern c j = vertexPattern c k → j = k :=
    by decide
  exact h c

private theorem onePattern_ne_zero (c : Fin 3) : onePattern c ≠ 0 := by
  intro h
  have hh := congrFun h c
  simp [onePattern] at hh

private theorem bit_step_of_diff {ι : Type} {x y : Bits ι}
    (h : ∃ i, x i ≠ y i ∧ ∀ j ≠ i, x j = y j) : Step x y := by
  classical
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp only [Pi.add_apply, unitBit_apply, ↓reduceIte]
    exact (show ∀ a b : ZMod 2, a ≠ b → b = a + 1 by decide) _ _ hi
  · simp [unitBit_apply, hj, hu j hj]

private theorem fixedPattern_step {a b : Fin 8} (h : (a, b) ∈ paletteEdges) :
    Step (fixedPattern a) (fixedPattern b) := by
  apply bit_step_of_diff
  exact (show ∀ a b : Fin 8, (a, b) ∈ paletteEdges →
    ∃ i, fixedPattern a i ≠ fixedPattern b i ∧
      ∀ j ≠ i, fixedPattern a j = fixedPattern b j by decide) a b h

private theorem vertexPattern_step (c : Fin 3) (k : Fin 3) :
    Step (vertexPattern c (Fin.castSucc k)) (vertexPattern c k.succ) := by
  apply bit_step_of_diff
  exact (show ∀ (c : Fin 3) (k : Fin 3),
    ∃ i, vertexPattern c (Fin.castSucc k) i ≠ vertexPattern c k.succ i ∧
      ∀ j ≠ i, vertexPattern c (Fin.castSucc k) j = vertexPattern c k.succ j by decide) c k

private def joinBits {ι κ : Type} (x : Bits ι) (y : Bits κ) : Bits (ι ⊕ κ) :=
  Sum.elim x y

private theorem join_step_left {ι κ : Type} {x y : Bits ι} (h : Step x y) (z : Bits κ) :
    Step (joinBits x z) (joinBits y z) := by
  classical
  obtain ⟨i, rfl⟩ := h
  refine ⟨.inl i, funext fun j => ?_⟩
  cases j <;> simp [joinBits, unitBit_apply]

private theorem join_step_right {ι κ : Type} {x y : Bits κ} (h : Step x y) (z : Bits ι) :
    Step (joinBits z x) (joinBits z y) := by
  classical
  obtain ⟨i, rfl⟩ := h
  refine ⟨.inr i, funext fun j => ?_⟩
  cases j <;> simp [joinBits, unitBit_apply]

private noncomputable def tagBits {ι : Type} : Option ι → Bits ι
  | none => 0
  | some i => unitBit i

private theorem tagBits_injective {ι : Type} : Function.Injective (tagBits (ι := ι)) := by
  classical
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have hh := congrFun h b
      simp [tagBits, unitBit_apply] at hh
  | some a =>
    cases b with
    | none =>
      have hh := congrFun h a
      simp [tagBits, unitBit_apply] at hh
    | some b =>
      exact congrArg some (unitBit_injective h)

private theorem tagBits_step {ι : Type} (i : ι) :
    Step (tagBits none) (tagBits (some i)) :=
  ⟨i, (zero_add (unitBit i)).symm⟩

private def firstTag {V E : Type} (p : E → Bool → V) : Node V E → Option V
  | .vertex v _ => some v
  | .junction e b _ => some (p e b)
  | _ => none

private def secondTag {V E : Type} : Node V E → Option E
  | .anchor e | .junction e _ _ | .port e _ => some e
  | _ => none

private def pattern {V E : Type} (p : E → Bool → V) (c : V → Fin 3) :
    Node V E → Bits (Fin 3)
  | .fixed k => fixedPattern k
  | .vertex v k => vertexPattern (c v) k
  | .anchor _ | .junction _ _ false => 0
  | .junction e b true | .port e b => onePattern (c (p e b))

private noncomputable def placement {V E : Type} (p : E → Bool → V) (c : V → Fin 3)
    (x : Node V E) : Bits (Fin 3 ⊕ (V ⊕ E)) :=
  joinBits (pattern p c x) (joinBits (tagBits (firstTag p x)) (tagBits (secondTag x)))

private theorem placement_injective {V E : Type} (p : E → Bool → V) (c : V → Fin 3)
    (hc : ∀ e, c (p e false) ≠ c (p e true)) : Function.Injective (placement p c) := by
  intro x y h
  have hp : pattern p c x = pattern p c y :=
    funext fun i => congrFun h (.inl i)
  have h₁ : firstTag p x = firstTag p y :=
    tagBits_injective (funext fun i => congrFun h (.inr (.inl i)))
  have h₂ : secondTag x = secondTag y :=
    tagBits_injective (funext fun i => congrFun h (.inr (.inr i)))
  have hc' (e : E) : Function.Injective (fun b => c (p e b)) := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact (hc e hab).elim
    · exact (hc e hab.symm).elim
    · rfl
  cases x <;> cases y <;> simp only [firstTag, secondTag, Option.some.injEq, Option.some_ne_none,
    reduceCtorEq] at h₁ h₂
  case fixed.fixed => exact congrArg Node.fixed (fixedPattern_injective hp)
  case vertex.vertex =>
    subst_vars
    exact congrArg (Node.vertex _) (vertexPattern_injective _ hp)
  case anchor.anchor => exact congrArg Node.anchor h₂
  case anchor.port => exact (onePattern_ne_zero _ hp.symm).elim
  case junction.junction e side sel e' side' sel' =>
    subst e'
    have hb := hc' e (congrArg c h₁)
    subst side'
    cases sel <;> cases sel'
    · rfl
    · exact (onePattern_ne_zero _ hp.symm).elim
    · exact (onePattern_ne_zero _ hp).elim
    · rfl
  case port.anchor => exact (onePattern_ne_zero _ hp).elim
  case port.port e side e' side' =>
    subst e'
    apply congrArg (Node.port e)
    apply hc' e
    apply unitBit_injective
    simpa only [pattern, onePattern_eq] using hp

private theorem fixedPattern_zero : fixedPattern 0 = 0 := by decide

private theorem fixedPattern_last : fixedPattern 7 = fun _ => 1 := by decide

private theorem placement_steps {V E : Type} (p : E → Bool → V) (c : V → Fin 3)
    (vs : List V) (es : List E) {a b : Node V E} (h : (a, b) ∈ puzzleEdges p vs es) :
    Step (placement p c a) (placement p c b) := by
  have paint (i : Fin 3) : Step 0 (onePattern i) :=
    ⟨i, by rw [zero_add, onePattern_eq]⟩
  simp only [puzzleEdges, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (⟨⟨i, j⟩, hij, he⟩ | ⟨v, _, hv⟩) | ⟨e, _, he⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact join_step_left (fixedPattern_step hij) _
  · simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [placement, firstTag, secondTag, pattern, vertexPattern,
        ↓reduceIte, fixedPattern_zero] using
        (join_step_right (join_step_left (tagBits_step v) (tagBits (none : Option E)))
          (0 : Bits (Fin 3)))
    · exact join_step_left (vertexPattern_step (c v) 0) _
    · exact join_step_left (vertexPattern_step (c v) 1) _
    · exact join_step_left (vertexPattern_step (c v) 2) _
    · simpa only [placement, firstTag, secondTag, pattern, fixedPattern_last,
        show vertexPattern (c v) 3 = fun _ => 1 from rfl] using
        (join_step_right (join_step_left (tagBits_step v).symm (tagBits (none : Option E)))
          (fun _ : Fin 3 => 1))
  · simp only [edgeEdges, List.mem_cons, List.mem_append, Prod.mk.injEq] at he
    have hside (s : Bool) (hh : (a, b) ∈ sideEdges p e s) :
        Step (placement p c a) (placement p c b) := by
      simp only [sideEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hh
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact join_step_right (join_step_right (tagBits_step e) _) _
      · exact join_step_right (join_step_left (tagBits_step (p e s)) _) _
      · exact join_step_right (join_step_right (tagBits_step e) _) _
      · exact join_step_left (paint _) _
      · exact join_step_right (join_step_left (tagBits_step (p e s)).symm _) _
      · exact join_step_left (paint _) _
    rcases he with ⟨rfl, rfl⟩ | hl | hr
    · simpa only [placement, firstTag, secondTag, pattern, fixedPattern_zero] using
        (join_step_right (join_step_right (tagBits_step e) (tagBits (none : Option V)))
          (0 : Bits (Fin 3)))
    · exact hside false hl
    · exact hside true hr

private def owner {V E : Type} (a : Node V E × Node V E) : Option (V ⊕ E) :=
  match a.2 with
  | .vertex v _ => some (.inl v)
  | .anchor e | .junction e _ _ | .port e _ => some (.inr e)
  | .fixed _ => match a.1 with
    | .vertex v _ => some (.inl v)
    | _ => none

private theorem owner_vertex {V E : Type} {v : V} {a : Node V E × Node V E}
    (ha : a ∈ vertexEdges v) : owner a = some (.inl v) := by
  simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem owner_edge {V E : Type} {p : E → Bool → V} {e : E} {a : Node V E × Node V E}
    (ha : a ∈ edgeEdges p e) : owner a = some (.inr e) := by
  simp only [edgeEdges, sideEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | (rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

private theorem owner_fixed {V E : Type} (a : Fin 8 × Fin 8) :
    owner ((.fixed a.1, .fixed a.2) : Node V E × Node V E) = none := rfl

private def rank {V E : Type} : Node V E → ℕ
  | .fixed k => if k = 7 then 11 else k.val
  | .vertex _ k => 7 + k.val
  | .anchor _ => 7
  | .junction _ _ s => if s then 10 else 9
  | .port _ _ => 11

private theorem rank_lt {V E : Type} {p : E → Bool → V} {vs : List V} {es : List E}
    {a : Node V E × Node V E} (h : a ∈ puzzleEdges p vs es) : rank a.1 < rank a.2 := by
  simp only [puzzleEdges, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (⟨⟨i, j⟩, hij, rfl⟩ | ⟨v, _, hv⟩) | ⟨e, _, he⟩
  · simp only [rank]
    exact (show ∀ i j : Fin 8, (i, j) ∈ paletteEdges →
      (if i = 7 then 11 else i.val) < (if j = 7 then 11 else j.val) by decide) i j hij
  · simp only [vertexEdges, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [rank]
  · simp only [edgeEdges, sideEdges, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | (rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [rank]

private theorem puzzleEdges_nodup {V E : Type} (p : E → Bool → V) {vs : List V} {es : List E}
    (hv : vs.Nodup) (he : es.Nodup) : (puzzleEdges p vs es).Nodup := by
  have hp : paletteEdges.Nodup := by decide
  have hfixed : Function.Injective (fun a : Fin 8 × Fin 8 =>
      ((Node.fixed a.1, Node.fixed a.2) : Node V E × Node V E)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  have hv' : (vs.flatMap (vertexEdges (E := E))).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun v _ => ?_, hv.imp fun {v w} hvw a ha hb => ?_⟩
    · simp [vertexEdges]
    · exact hvw (by simpa using (owner_vertex ha).symm.trans (owner_vertex hb))
  have he' : (es.flatMap (edgeEdges p)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun e _ => ?_, he.imp fun {e f} hef a ha hb => ?_⟩
    · simp [edgeEdges, sideEdges]
    · exact hef (by simpa using (owner_edge ha).symm.trans (owner_edge hb))
  unfold puzzleEdges
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hp.map hfixed, hv', ?_⟩, he', ?_⟩
  · intro a ha b hb hab
    subst b
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hb
    have hh := (owner_fixed x).symm.trans (owner_vertex hv)
    cases hh
  · intro a ha b hb hab
    subst b
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hb
    rcases List.mem_append.mp ha with hh | hh
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hh
      have hf := (owner_fixed x).symm.trans (owner_edge he)
      cases hf
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hh
      have h := (owner_vertex hv).symm.trans (owner_edge he)
      cases h

private def namedEdges {V E : Type} (name : Node V E → ℕ) (p : E → Bool → V)
    (vs : List V) (es : List E) : List (ℕ × ℕ) :=
  (puzzleEdges p vs es).map fun a => (name a.1, name a.2)

private theorem puzzle_wellFormed {V E : Type} {N : ℕ} {name : Node V E → ℕ}
    (hn : Function.Injective name) (hN : ∀ a, name a < N) (p : E → Bool → V)
    {vs : List V} {es : List E} (hv : vs.Nodup) (he : es.Nodup) :
    WellFormed (N, namedEdges name p vs es) := by
  refine ⟨(puzzleEdges_nodup p hv he).map (fun a b h =>
    Prod.ext (hn (congrArg Prod.fst h)) (hn (congrArg Prod.snd h))), ?_⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hr := rank_lt hx
  refine ⟨hN _, hN _, fun h => (ne_of_lt hr) (congrArg rank (hn h)), ?_⟩
  intro hb
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
  have heq : y = (x.2, x.1) :=
    Prod.ext (hn (congrArg Prod.fst hxy)) (hn (congrArg Prod.snd hxy))
  subst y
  exact (not_lt_of_gt hr) (rank_lt hy)

private noncomputable def extendPlacement {X ι : Type} {N : ℕ}
    (name : X → Fin N) (f : X → Bits ι) (a : Fin N) : Bits (ι ⊕ Fin N) := by
  classical
  exact if h : ∃ x, name x = a then joinBits (f h.choose) 0 else joinBits 0 (unitBit a)

private theorem extendPlacement_named {X ι : Type} {N : ℕ} {name : X → Fin N}
    (hn : Function.Injective name) (f : X → Bits ι) (x : X) :
    extendPlacement name f (name x) = joinBits (f x) 0 := by
  classical
  have h : ∃ y, name y = name x := ⟨x, rfl⟩
  unfold extendPlacement
  rw [dite_eq_left h, hn h.choose_spec]

private theorem extendPlacement_injective {X ι : Type} {N : ℕ} {name : X → Fin N}
    (hn : Function.Injective name) {f : X → Bits ι} (hf : Function.Injective f) :
    Function.Injective (extendPlacement name f) := by
  classical
  intro a b h
  by_cases ha : ∃ x, name x = a
  · obtain ⟨x, rfl⟩ := ha
    by_cases hb : ∃ y, name y = b
    · obtain ⟨y, rfl⟩ := hb
      rw [extendPlacement_named hn, extendPlacement_named hn] at h
      exact congrArg name (hf (funext fun i => congrFun h (.inl i)))
    · rw [extendPlacement_named hn] at h
      have he := congrFun h (.inr b)
      rw [extendPlacement, dite_eq_right hb] at he
      simp [joinBits, unitBit_apply] at he
  · by_cases hb : ∃ y, name y = b
    · obtain ⟨y, rfl⟩ := hb
      rw [extendPlacement_named hn] at h
      have he := congrFun h (.inr a)
      rw [extendPlacement, dite_eq_right ha] at he
      simp [joinBits, unitBit_apply] at he
    · simp only [extendPlacement, dite_eq_right ha, dite_eq_right hb] at h
      exact unitBit_injective (funext fun i => congrFun h (.inr i))

private theorem puzzle_feasible {V E : Type} [Finite V] [Finite E] {N : ℕ}
    {name : Node V E → ℕ} (hn : Function.Injective name) (hN : ∀ a, name a < N)
    (p : E → Bool → V) (vs : List V) (es : List E) (hv : ∀ v, v ∈ vs) (he : ∀ e, e ∈ es) :
    CubicalGraphRecognitionFeasible (N, namedEdges name p vs es) ↔
      ∃ c : V → Fin 3, ∀ e, c (p e false) ≠ c (p e true) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let key (a : Node V E) : Fin N := ⟨name a, hN a⟩
  have hkey : Function.Injective key := fun _ _ h => hn (congrArg Fin.val h)
  constructor
  · rintro ⟨d, ⟨f⟩⟩
    let F : Node V E → Bits (Fin d) := fun a j => (f (key a) j).toNat
    have hF : Function.Injective F :=
      fun _ _ h => hkey (f.injective (funext fun j => boolBit_injective (congrFun h j)))
    apply extract_coloring p vs es hv he hF
    intro a b hab
    have hne : a ≠ b := fun h => (ne_of_lt (rank_lt hab)) (congrArg rank h)
    apply step_iff_adj.2 (f.toHom.map_adj ?_)
    exact (fromRel_adj _ _ _).2
      ⟨fun h => hne (hkey h), Or.inl (List.mem_map.2 ⟨(a, b), hab, rfl⟩)⟩
  · rintro ⟨c, hc⟩
    let F := extendPlacement key (placement p c)
    have hF := extendPlacement_injective hkey (placement_injective p c hc)
    choose f hf using fun a => bits_cube (F a)
    let ε := Fintype.equivFin ((Fin 3 ⊕ (V ⊕ E)) ⊕ Fin N)
    refine ⟨_, ⟨⟨f, fun {a b} h => ?_⟩, ?_⟩⟩
    · have adjacent {a b : Fin N} (hab : (a.val, b.val) ∈ namedEdges name p vs es) :
          Step (F a) (F b) := by
        obtain ⟨⟨u, v⟩, huv, h⟩ := List.mem_map.mp hab
        have hau : key u = a := Fin.ext (congrArg Prod.fst h)
        have hbv : key v = b := Fin.ext (congrArg Prod.snd h)
        rw [← hau, ← hbv]
        change Step (extendPlacement key _ _) (extendPlacement key _ _)
        rw [extendPlacement_named hkey, extendPlacement_named hkey]
        exact join_step_left (placement_steps p c vs es huv) _
      rw [← step_iff_adj, hf a, hf b]
      apply step_iso
      rcases ((fromRel_adj _ _ _).mp h).2 with hab | hba
      · exact adjacent hab
      · exact (adjacent hba).symm
    · intro a b hab
      apply hF
      funext i
      have hh := congrFun ((hf a).symm.trans ((congrArg
        (fun x : Fin _ → Bool => fun j => ((x j).toNat : ZMod 2)) hab).trans (hf b))) (ε i)
      simpa [ε, Function.comp_def] using hh

-- Vertex indices have a four-bit constructor prefix and a unary suffix of ones.
-- The unused binary labels in the interval are isolated vertices.
private def prefixBits (k : Fin 16) : List Bool :=
  [k.val.testBit 0, k.val.testBit 1, k.val.testBit 2, k.val.testBit 3]

private def tagCode : Fin 4 ⊕ Option (Bool × Option Bool) → Fin 16
  | .inl k => ⟨k.val, by omega⟩
  | .inr none => 4
  | .inr (some (b, some s)) => if b then if s then 8 else 7 else if s then 6 else 5
  | .inr (some (b, none)) => if b then 10 else 9

private theorem tagCode_injective : Function.Injective tagCode := by decide

private def nameKey {V E α : Type} (v : V → α) (e : E → α) :
    Node V E → Fin 8 ⊕ (Fin 16 × α)
  | .fixed k => .inl k
  | .vertex i k => .inr (tagCode (.inl k), v i)
  | .anchor i => .inr (tagCode (.inr none), e i)
  | .junction i b s => .inr (tagCode (.inr (some (b, some s))), e i)
  | .port i b => .inr (tagCode (.inr (some (b, none))), e i)

private theorem nameKey_injective {V E α : Type} {v : V → α} {e : E → α}
    (hv : Function.Injective v) (he : Function.Injective e) :
    Function.Injective (nameKey v e) := by
  intro x y h
  cases x <;> cases y
  all_goals
    first
    | exact congrArg Node.fixed (Sum.inl.inj h)
    | cases h
    | obtain ⟨hk, hi⟩ := Prod.mk.inj (Sum.inr.inj h)
      have ht := tagCode_injective hk
      first
      | exact congrArg₂ Node.vertex (hv hi) (Sum.inl.inj ht)
      | exact congrArg Node.anchor (he hi)
      | exact congrArg₂ Node.port (he hi)
          (congrArg Prod.fst (Option.some.inj (Sum.inr.inj ht)))
      | obtain ⟨hb, hs⟩ := Prod.mk.inj (Option.some.inj (Sum.inr.inj ht))
        rw [he hi, hb, Option.some.inj hs]
      | cases ht

private def keyWord : Fin 8 ⊕ (Fin 16 × List Bool) → List Bool
  | .inl k => bitEncode k.val
  | .inr (k, s) => prefixBits k ++ true :: s

private def nodeWord {V E : Type} (v : V → List Bool) (e : E → List Bool) (a : Node V E) :
    List Bool :=
  keyWord (nameKey v e a)

private def binaryWithPrefix : List Bool → PosNum → PosNum
  | [], n => n
  | false :: bs, n => .bit0 (binaryWithPrefix bs n)
  | true :: bs, n => .bit1 (binaryWithPrefix bs n)

private theorem encode_binaryWithPrefix (bs : List Bool) (n : PosNum) :
    bitEncode ((binaryWithPrefix bs n : PosNum) : ℕ) =
      bs ++ Computability.encodePosNum n := by
  change Computability.encodeNum (((binaryWithPrefix bs n : PosNum) : ℕ) : Num) = _
  rw [PosNum.of_to_nat]
  change Computability.encodePosNum (binaryWithPrefix bs n) = _
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [binaryWithPrefix, Computability.encodePosNum, ih]

private def namePos (k : Fin 16) (n : ℕ) : PosNum :=
  binaryWithPrefix (prefixBits k) (binaryWithPrefix (List.replicate n true) 1)

private theorem encode_namePos (k : Fin 16) (n : ℕ) :
    bitEncode (namePos k n : ℕ) = prefixBits k ++ true :: List.replicate n true := by
  rw [namePos, encode_binaryWithPrefix]
  have h := encode_binaryWithPrefix (List.replicate n true) 1
  have eq : Computability.encodePosNum (binaryWithPrefix (List.replicate n true) 1) =
      List.replicate n true ++ [true] := by
    change Computability.encodeNum
      (((binaryWithPrefix (List.replicate n true) 1 : PosNum) : ℕ) : Num) = _
      at h
    rwa [PosNum.of_to_nat] at h
  rw [eq, ← List.replicate_succ, List.replicate_succ']

private def namedKey : Fin 8 ⊕ (Fin 16 × ℕ) → ℕ
  | .inl k => k.val
  | .inr (k, n) => namePos k n

private theorem namedKey_injective : Function.Injective namedKey := by
  have hsmall (i : Fin 8) : (bitEncode i.val).length ≤ 3 :=
    (show ∀ a : Fin 8, (bitEncode a.val).length ≤ 3 by decide) i
  have hprefix : Function.Injective prefixBits := by decide
  have hlen (k : Fin 16) (n : ℕ) : (bitEncode (namePos k n : ℕ)).length = n + 5 := by
    rw [encode_namePos]
    simp [prefixBits]
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr k =>
      have he := congrArg (fun z : ℕ => (bitEncode z).length) h
      change (bitEncode i.val).length = (bitEncode (namePos k.1 k.2 : ℕ)).length at he
      rw [hlen] at he
      have := hsmall i
      omega
  | inr k =>
    cases b with
    | inl i =>
      have he := congrArg (fun z : ℕ => (bitEncode z).length) h
      change (bitEncode (namePos k.1 k.2 : ℕ)).length = (bitEncode i.val).length at he
      rw [hlen] at he
      have := hsmall i
      omega
    | inr j =>
      have hbits := congrArg (fun z : ℕ => bitEncode z) h
      change bitEncode (namePos k.1 k.2 : ℕ) = bitEncode (namePos j.1 j.2 : ℕ) at hbits
      have hsize := congrArg List.length hbits
      rw [hlen, hlen] at hsize
      have hp := congrArg (List.take 4) hbits
      rw [encode_namePos, encode_namePos] at hp
      have hk (q : Fin 16) (bs : List Bool) : (prefixBits q ++ bs).take 4 = prefixBits q :=
        List.take_append_of_le_length (by simp [prefixBits]) |>.trans (by simp [prefixBits])
      rw [hk, hk] at hp
      exact congrArg Sum.inr (Prod.ext (hprefix hp) (by omega))

private def name {n m : ℕ} (a : Node (Fin n) (Fin m)) : ℕ :=
  namedKey (nameKey Fin.val (fun e : Fin m => n + e.val) a)

private theorem name_injective {n m : ℕ} : Function.Injective (name (n := n) (m := m)) :=
  namedKey_injective.comp (nameKey_injective Fin.val_injective fun _ _ h =>
    Fin.ext (Nat.add_left_cancel h))

private theorem encode_name {n m : ℕ} (a : Node (Fin n) (Fin m)) :
    bitEncode (name a) = nodeWord (fun i : Fin n => List.replicate i.val true)
      (fun j : Fin m => List.replicate (n + j.val) true) a := by
  cases a <;> simp only [name, nodeWord, nameKey, namedKey, keyWord, encode_namePos]

private def countPos (s : ℕ) : PosNum := binaryWithPrefix (List.replicate (s + 5) true) 1

private theorem countWord (s : ℕ) : bitEncode (countPos s : ℕ) = List.replicate (s + 6) true := by
  rw [countPos, encode_binaryWithPrefix]
  change List.replicate (s + 5) true ++ [true] = _
  rw [← List.replicate_succ']

private theorem name_lt_count {n m s : ℕ} (h : n + m ≤ s) (a : Node (Fin n) (Fin m)) :
    name a < (countPos s : ℕ) := by
  open MetaMathlibExt.BinaryNatEncoding in
  have hs : (countPos s : ℕ).size = s + 6 := by
    rw [← length_bitEncode, countWord, List.length_replicate]
  have hn : (name a).size ≤ s + 5 := by
    rw [← MetaMathlibExt.BinaryNatEncoding.length_bitEncode, encode_name]
    cases a with
    | fixed k =>
      change (bitEncode k.val).length ≤ _
      rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr (show k.val < 2 ^ 3 from k.isLt)).trans (by omega)
    | vertex v k => simp [nodeWord, keyWord, nameKey, prefixBits]; omega
    | anchor e => simp [nodeWord, keyWord, nameKey, prefixBits]; omega
    | junction e b t => simp [nodeWord, keyWord, nameKey, prefixBits]; omega
    | port e b => simp [nodeWord, keyWord, nameKey, prefixBits]; omega
  exact (Nat.size_le.mp hn).trans_le (Nat.lt_size.mp (by omega : s + 5 < (countPos s : ℕ).size))

private def edgeWord (a b : List Bool) : List Bool := delimit (delimit a ++ b)

private def wordEdges {V E : Type} (v : V → List Bool) (e : E → List Bool)
    (as : List (Node V E × Node V E)) : List Bool :=
  as.flatMap fun a => edgeWord (nodeWord v e a.1) (nodeWord v e a.2)

private def paletteWord : List Bool :=
  wordEdges (V := Unit) (E := Unit) (fun _ => []) (fun _ => [])
    (paletteEdges.map fun a => (.fixed a.1, .fixed a.2))

private def vertexWord (w : List Bool) : List Bool :=
  wordEdges (V := Unit) (E := Unit) (fun _ => w) (fun _ => []) (vertexEdges ())

private def gadgetWord (w u v : List Bool) : List Bool :=
  wordEdges id (fun _ : Unit => w) (edgeEdges (fun _ b => if b then v else u) ())

open Cslib.Complexity (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem polyConstant (w : List Bool) : IsPolyTime (fun _ : List Bool => w) := by
  let step := fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))
  have h (x : List Bool) : scan step (fun _ => w) () x = w := by
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  rw [← funext h]
  exact polyScan step (fun _ => w) ()

private def unaryHead : List Bool → List Bool :=
  scan (fun q b : Bool => (q && b, if q && b then [true] else [])) (fun _ => []) true

private def unaryTail : List Bool → List Bool :=
  scan (fun q b : Bool => (q && b, if q then [] else [b])) (fun _ => []) true

private theorem appendUnary (n : ℕ) (x : List Bool) :
    unaryHead (List.replicate n true ++ false :: x) = List.replicate n true ∧
      unaryTail (List.replicate n true ++ false :: x) = x := by
  have tail (w : List Bool) :
      scan (fun q b : Bool => (q && b, if q then [] else [b])) (fun _ => []) false w = w := by
    induction w <;> simp_all [scan]
  have head (w : List Bool) :
      scan (fun q b : Bool => (q && b, if q && b then [true] else []))
        (fun _ => []) false w = [] := by
    induction w <;> simp_all [scan]
  induction n with
  | zero => exact ⟨head x, tail x⟩
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private theorem unaryLengths (x : List Bool) :
    (unaryHead x).length + (unaryTail x).length ≤ x.length ∧
      (x ≠ [] → (unaryTail x).length < x.length) := by
  induction x with
  | nil => simp [unaryHead, unaryTail, scan]
  | cons b x ih =>
    cases b
    · have hh : unaryHead (false :: x) = [] := (appendUnary 0 x).1
      have ht : unaryTail (false :: x) = x := (appendUnary 0 x).2
      simp [hh, ht]
    · have hh : unaryHead (true :: x) = true :: unaryHead x := rfl
      have ht : unaryTail (true :: x) = unaryTail x := rfl
      rw [hh, ht]
      simp only [List.length_cons]
      omega

private theorem poly_prefixWord (k : Fin 16) {f : List Bool → List Bool}
    (hf : IsPolyTime f) : IsPolyTime (fun x => prefixBits k ++ true :: f x) :=
  polyAppend (polyConstant (prefixBits k))
    (polyAppend (f := fun _ => [true]) (g := f) (polyConstant [true]) hf)

private theorem poly_edgeWord {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => edgeWord (f x) (g x)) :=
  (polyPack hf hg).comp polyDelimit

private theorem poly_vertexWord {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => vertexWord (f x)) := by
  simp only [vertexWord, vertexEdges, wordEdges, List.flatMap_cons, List.flatMap_nil, nodeWord,
    nameKey, keyWord]
  repeat' first
    | exact polyConstant _
    | exact poly_prefixWord _ hf
    | apply poly_edgeWord
    | apply polyAppend

private theorem poly_gadgetWord {f g h : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun x => gadgetWord (f x) (g x) (h x)) := by
  simp only [gadgetWord, edgeEdges, sideEdges, wordEdges, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, nodeWord, nameKey, keyWord, Bool.false_eq_true, ↓reduceIte, id_eq]
  repeat' first
    | exact polyConstant _
    | exact poly_prefixWord _ hf
    | exact poly_prefixWord _ hg
    | exact poly_prefixWord _ hh
    | apply poly_edgeWord
    | apply polyAppend

private theorem length_vertexWord (w : List Bool) :
    (vertexWord w).length ≤ 40 * (w.length + 1) + 200 := by
  have h : (7 : ℕ).size = 3 := by decide
  simp [vertexWord, vertexEdges, wordEdges, nodeWord, nameKey, keyWord, edgeWord,
    length_delimit, prefixBits, h]
  omega

private theorem length_gadgetWord (w u v : List Bool) :
    (gadgetWord w u v).length ≤ 100 * (w.length + u.length + v.length + 1) + 600 := by
  simp [gadgetWord, edgeEdges, sideEdges, wordEdges, nodeWord, nameKey, keyWord, edgeWord,
    length_delimit, prefixBits]
  omega

-- A state holds a phase bit, a unary index, the unprocessed input and the edge list emitted so far.
private def emissionState (phase : Bool) (idx pending out : List Bool) : List Bool :=
  phase :: (delimit idx ++ (delimit pending ++ out))

private def emissionIndex (s : List Bool) : List Bool := firstFrame s.tail
private def emissionPending (s : List Bool) : List Bool := firstFrame (afterFrame s.tail)
private def emissionOut (s : List Bool) : List Bool := afterFrame (afterFrame s.tail)

private theorem state_fields (b : Bool) (k x o : List Bool) :
    emissionIndex (emissionState b k x o) = k ∧
      emissionPending (emissionState b k x o) = x ∧ emissionOut (emissionState b k x o) = o := by
  simp [emissionIndex, emissionPending, emissionOut, emissionState]

private theorem poly_state {b : List Bool → Bool} {k x o : List Bool → List Bool}
    (hb : IsPolyTime b) (hk : IsPolyTime k) (hx : IsPolyTime x) (ho : IsPolyTime o) :
    IsPolyTime (fun s => emissionState (b s) (k s) (x s) (o s)) :=
  polyAppend (hb.comp MetaMathlibExt.ComplexityTheory.isPolyTime_singleton)
    (polyPack hk (polyPack hx ho))

private def emissionStep (s : List Bool) : List Bool :=
  let k := emissionIndex s
  let x := emissionPending s
  let o := emissionOut s
  if x.isEmpty then s
  else if s.headD false then
    emissionState true (true :: k) (unaryTail (unaryTail x))
      (o ++ gadgetWord k (unaryHead x) (unaryHead (unaryTail x)))
  else if x.headD false then
    emissionState false (true :: k) x.tail (o ++ vertexWord k)
  else emissionState true k x.tail o

private theorem poly_emissionStep : IsPolyTime emissionStep := by
  have hk := polyTail.comp polyFirstFrame
  have hx := (polyTail.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyTail.comp polyAfterFrame).comp polyAfterFrame
  have hbase : IsPolyTime (id : List Bool → List Bool) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hhead : IsPolyTime unaryHead := polyScan _ _ _
  have htail : IsPolyTime unaryTail := polyScan _ _ _
  have hk' := polyAppend (polyConstant [true]) hk
  exact polyIte (hx.comp polyIsEmpty) hbase <|
    polyIte (polyHead hbase)
      (poly_state (polyHead (polyConstant [true])) hk' ((hx.comp htail).comp htail)
        (polyAppend ho (poly_gadgetWord hk (hx.comp hhead) ((hx.comp htail).comp hhead))))
      (polyIte (polyHead hx)
        (poly_state (polyHead (polyConstant [])) hk' (hx.comp polyTail)
          (polyAppend ho (poly_vertexWord hk)))
        (poly_state (polyHead (polyConstant [true])) hk (hx.comp polyTail) ho))

private def workLength (s : List Bool) : ℕ :=
  (emissionIndex s).length + (emissionPending s).length

private theorem workLength_le (s : List Bool) : 2 * workLength s + (emissionOut s).length ≤
    s.length := by
  have h₁ := length_frames s.tail
  have h₂ := length_frames (afterFrame s.tail)
  have h₃ : s.tail.length ≤ s.length := by cases s <;> simp
  unfold workLength emissionIndex emissionPending emissionOut
  omega

private theorem emissionStep_length (s : List Bool) :
    workLength (emissionStep s) ≤ workLength s ∧
      (emissionStep s).length ≤ s.length + 200 * workLength s + 800 := by
  have hframe := workLength_le s
  unfold emissionStep
  dsimp only
  by_cases hx : (emissionPending s).isEmpty = true
  · rw [ite_eq_left hx]
    omega
  rw [ite_eq_right hx]
  have hp : emissionPending s ≠ [] := fun he => hx (by rw [he]; rfl)
  have htail : (emissionPending s).tail.length + 1 = (emissionPending s).length := by
    cases h : emissionPending s <;> simp_all
  have h₁ := unaryLengths (emissionPending s)
  have h₂ := unaryLengths (unaryTail (emissionPending s))
  have hv := length_vertexWord (emissionIndex s)
  have he := length_gadgetWord (emissionIndex s) (unaryHead (emissionPending s))
    (unaryHead (unaryTail (emissionPending s)))
  have hwork (b : Bool) (k x o : List Bool) :
      workLength (emissionState b k x o) = k.length + x.length := by
    simp only [workLength, (state_fields b k x o).1, (state_fields b k x o).2.1]
  split
  · rw [hwork]
    simp only [workLength, emissionState, List.length_cons, List.length_append,
      length_delimit] at hframe ⊢
    have := h₁.2 hp
    omega
  · split <;> rw [hwork] <;>
      simp only [workLength, emissionState, List.length_cons, List.length_append,
        length_delimit] at hframe ⊢ <;> omega

private theorem emissionIter_length (i : ℕ) (s : List Bool) :
    workLength (emissionStep^[i] s) ≤ workLength s ∧
      (emissionStep^[i] s).length ≤ s.length + i * (200 * workLength s + 800) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h := emissionStep_length (emissionStep^[i] s)
    exact ⟨h.1.trans ih.1, by omega⟩

-- The iteration machine counts the initial input symbols. The processed edge list can grow
-- quadratically, so its run uses a polynomial bound on all the intermediate representations.
open Turing Function MetaMathlibExt.TM2Composition MetaMathlibExt.TM2Iteration in
private theorem poly_boundedIterate {f : List Bool → List Bool} (hf : IsPolyTime f)
    (B : Polynomial ℕ)
    (hB : ∀ s : List Bool, ∀ i ≤ (bitEncode s).length + 1,
      (bitEncode (f^[i] s)).length ≤ B.eval (bitEncode s).length) :
    IsPolyTime (fun s => f^[(bitEncode s).length + 1] s) := by
  obtain ⟨m⟩ := hf
  change TM2ComputableInPolyTime (bitEncode (α := List Bool)) bitEncode f at m
  let φ := glue m m
  let T := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (m.time.comp B + Polynomial.C 4 * B + Polynomial.C 3)
  refine ⟨{ tm := iterTM m.tm φ
            inputAlphabet := m.inputAlphabet
            outputAlphabet := m.outputAlphabet
            time := T
            outputsFun := fun s => Classical.choice ?_ }⟩
  let L := (bitEncode s).length
  have hL : (inp m s).length = L := by simp [inp, L]
  have h₁ := cnt_loop φ (inp m s) m.tm.initialState none (initList m.tm (inp m s)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at h₁
  have h₂ := rst_loop φ ((inp m s).reverse ++ []) m.tm.initialState none (fun _ => [])
    ((inp m s).reverse ++ [])
  have ht : ((inp m s).reverse ++ []).reverse ++
      (fun _ => ([] : List (X m.tm))) m.tm.k₀ = inp m s := by simp
  rw [ht, update_nil_eq_initList] at h₂
  obtain ⟨k, hk, h₃⟩ := run_loop m (B.eval L) L s ((inp m s).reverse ++ [])
    (by simp [hL]) (hB s)
  let cost := k + (2 * ((inp m s).reverse ++ []).length + 1) + (2 * (inp m s).length + 1)
  refine ⟨⟨⟨cost, ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM m.tm φ).step)^[cost]
      (some (initList (iterTM m.tm φ) (inp m s))) =
        some (haltList (iterTM m.tm φ) (out m (f^[L+1] s)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog m.tm φ)))^[cost] _ = _
    dsimp only [cost]
    erw [iterate_add_apply (flip bind (TM2.step (prog m.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog m.tm φ)))]
    erw [h₁, h₂]
    exact h₃
  · change cost ≤ T.eval L
    simp only [cost, List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hL,
      T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hk _) _).trans_eq (by omega)

private theorem poly_runEmission :
    IsPolyTime (fun s : List Bool => emissionStep^[(bitEncode s).length + 1] s) := by
  refine poly_boundedIterate poly_emissionStep
    (Polynomial.C 3000 * (Polynomial.X + 1) ^ 2) (fun s i hi => ?_)
  rw [length_bitEncode_bits] at hi
  simp only [length_bitEncode_bits, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hn := workLength_le s
  have hl := (emissionIter_length i s).2
  calc
    _ ≤ 3 * (s.length + (3 * s.length + 1) * (200 * (3 * s.length) + 800)) := by
      apply Nat.mul_le_mul_left
      exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul hi (by omega)) _)
    _ ≤ _ := by
      ring_nf
      omega

private def vertexStream (start count : ℕ) : List Bool :=
  (List.range' start count).flatMap fun k => vertexWord (List.replicate k true)

private def edgeStream (start : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  (es.zipIdx start).flatMap fun ((u, v), k) =>
    gadgetWord (List.replicate k true) (List.replicate u true) (List.replicate v true)

private theorem emissionStep_state (b : Bool) (k x o : List Bool) :
    emissionStep (emissionState b k x o) =
      if x.isEmpty then emissionState b k x o
      else if b then
        emissionState true (true :: k) (unaryTail (unaryTail x))
          (o ++ gadgetWord k (unaryHead x) (unaryHead (unaryTail x)))
      else if x.headD false then
        emissionState false (true :: k) x.tail (o ++ vertexWord k)
      else emissionState true k x.tail o := by
  simp only [emissionStep, (state_fields b k x o).1, (state_fields b k x o).2.1,
    (state_fields b k x o).2.2]
  rfl

private theorem vertexStep (k : ℕ) (x o : List Bool) :
    emissionStep (emissionState false (List.replicate k true) (true :: x) o) =
      emissionState false (List.replicate (k+1) true) x
        (o ++ vertexWord (List.replicate k true)) := by
  rw [emissionStep_state, List.replicate_succ]
  rfl

private theorem switchStep (k : ℕ) (x o : List Bool) :
    emissionStep (emissionState false (List.replicate k true) (false :: x) o) =
      emissionState true (List.replicate k true) x o := by
  rw [emissionStep_state]
  rfl

private theorem edgeStep (k u v : ℕ) (xs o : List Bool) :
    emissionStep (emissionState true (List.replicate k true)
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: xs)) o) =
      emissionState true (List.replicate (k+1) true) xs
        (o ++ gadgetWord (List.replicate k true) (List.replicate u true)
          (List.replicate v true)) := by
  have hx : (List.replicate u true ++
      false :: (List.replicate v true ++ false :: xs)).isEmpty = false := by
    cases u <;> rfl
  simp only [emissionStep_state, hx, Bool.false_eq_true, ite_false, ite_true, (appendUnary u _).1,
    (appendUnary u _).2, (appendUnary v xs).1, (appendUnary v xs).2, List.replicate_succ]

private theorem run_vertices (x : List Bool) (n k : ℕ) (o : List Bool) :
    emissionStep^[n+1] (emissionState false (List.replicate k true)
      (List.replicate n true ++ false :: x) o) =
      emissionState true (List.replicate (k + n) true) x (o ++ vertexStream k n) := by
  induction n generalizing k o with
  | zero => simpa [vertexStream] using switchStep k x o
  | succ n ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ]
    change emissionStep^[n+1] (emissionStep (emissionState false (List.replicate k true)
      (true :: (List.replicate n true ++ false :: x)) o)) = _
    rw [vertexStep, ih]
    simp [vertexStream, List.range'_succ, List.append_assoc,
      show k + (n + 1) = k + 1 + n by omega]

private theorem edgeBits_cons (u v : ℕ) (es : List (ℕ × ℕ)) :
    edgeBits ((u, v) :: es) =
      List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
  simp [edgeBits, List.append_assoc]

private theorem run_edges (es : List (ℕ × ℕ)) (k : ℕ) (o : List Bool) :
    emissionStep^[es.length] (emissionState true (List.replicate k true) (edgeBits es) o) =
      emissionState true (List.replicate (k + es.length) true) [] (o ++ edgeStream k es) := by
  induction es generalizing k o with
  | nil => simp [edgeBits, edgeStream]
  | cons uv es ih =>
    obtain ⟨u, v⟩ := uv
    rw [List.length_cons, Function.iterate_succ_apply, edgeBits_cons, edgeStep, ih]
    simp [edgeStream, List.zipIdx_cons, List.append_assoc,
      show k + (es.length + 1) = k + 1 + es.length by omega]

private theorem min_encodeE_length (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length + 1 ≤ (encodeE n es).length := by
  rw [encodeE_eq]
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons uv es ih =>
      obtain ⟨u, v⟩ := uv
      simp only [edgeBits_cons, List.length_cons, List.length_append, List.length_replicate]
      omega
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private def initialEmission (x : List Bool) : List Bool := emissionState false [] x paletteWord

private def headerWord (x : List Bool) : List Bool := List.replicate (x.length+6) true

private def cubeReduce (x : List Bool) : List Bool :=
  delimit (headerWord x) ++
    emissionOut (emissionStep^[(bitEncode (initialEmission x)).length + 1] (initialEmission x))

private theorem poly_headerWord : IsPolyTime headerWord := by
  let step := fun (_ : Unit) (_ : Bool) => ((), [true])
  have h (x : List Bool) :
      scan step (fun _ => List.replicate 6 true) () x = headerWord x := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [show scan step (fun _ => List.replicate 6 true) () (b :: x) =
          true :: scan step (fun _ => List.replicate 6 true) () x from rfl, ih]
      simp [headerWord, ← List.replicate_succ, Nat.add_right_comm]
  rw [← funext h]
  exact polyScan step (fun _ => List.replicate 6 true) ()

private theorem poly_cubeReduce : IsPolyTime cubeReduce := by
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hi : IsPolyTime initialEmission :=
    poly_state (polyHead (polyConstant [])) (polyConstant []) hid (polyConstant paletteWord)
  have ho : IsPolyTime emissionOut :=
    (polyTail.comp polyAfterFrame).comp polyAfterFrame
  exact polyPack poly_headerWord (hi.comp (poly_runEmission.comp ho))

private theorem cubeReduce_words (n : ℕ) (es : List (ℕ × ℕ)) :
    cubeReduce (encodeE n es) =
      delimit (headerWord (encodeE n es)) ++ (paletteWord ++ vertexStream 0 n ++ edgeStream n es) :=
    by
  let x := encodeE n es
  let s := initialEmission x
  have hx : x = List.replicate n true ++ false :: edgeBits es := encodeE_eq n es
  have hlen : n + 1 + es.length ≤ (bitEncode s).length + 1 := by
    have h := min_encodeE_length n es
    rw [length_bitEncode_bits]
    simp only [s, x, initialEmission, emissionState, List.length_cons, List.length_append,
      length_delimit, List.length_nil]
    omega
  have hrun :
      emissionStep^[n+1+es.length] s = emissionState true (List.replicate (n+es.length) true)
        [] (paletteWord ++ vertexStream 0 n ++ edgeStream n es) := by
    rw [Nat.add_comm (n+1), Function.iterate_add_apply]
    change emissionStep^[es.length] (emissionStep^[n+1]
      (emissionState false (List.replicate 0 true) x paletteWord)) = _
    rw [hx, run_vertices, Nat.zero_add, run_edges]
  have hfix :
      emissionStep (emissionState true (List.replicate (n+es.length) true) []
        (paletteWord ++ vertexStream 0 n ++ edgeStream n es)) =
        emissionState true (List.replicate (n+es.length) true) []
          (paletteWord ++ vertexStream 0 n ++ edgeStream n es) := by
    rw [emissionStep, (state_fields true _ _ _).2.1]
    rfl
  unfold cubeReduce
  change _ ++ emissionOut (emissionStep^[(bitEncode s).length + 1] s) = _
  rw [← Nat.sub_add_cancel hlen, Function.iterate_add_apply, hrun,
    Function.iterate_fixed hfix, (state_fields true _ _ _).2.2]

private def endpoints {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (j : Fin es.length) (b : Bool) : Fin n :=
  let e := es[j.val]
  let hb := h e (List.getElem_mem _)
  if b then ⟨e.2, hb.2⟩ else ⟨e.1, hb.1⟩

private theorem proper_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ c, ColProper c es) ↔
      ∃ c : Fin n → Fin 3, ∀ j, c (endpoints h j false) ≠ c (endpoints h j true) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨(fun i => c i.val), fun j => hc es[j.val] (List.getElem_mem _)⟩
  · rintro ⟨c, hc⟩
    let d (i : ℕ) := if hi : i < n then c ⟨i, hi⟩ else 0
    refine ⟨d, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hh := h es[j] (List.getElem_mem hj)
    simpa only [d, dite_eq_left hh.1, dite_eq_left hh.2, endpoints, Bool.false_eq_true,
      ite_false, ite_true] using hc ⟨j, hj⟩

private theorem zipIdx_finRange {α : Type} (l : List α) (i : ℕ) :
    l.zipIdx i = (List.finRange l.length).map (fun j => (l[j.val], i+j.val)) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    simp [List.zipIdx_cons, List.finRange_succ, ih, List.map_map, Nat.add_assoc,
      Nat.add_comm 1]

private theorem bitEncode_namedEdges {n m : ℕ} (p : Fin m → Bool → Fin n) (vs : List (Fin n))
    (es : List (Fin m)) :
    bitEncode (namedEdges name p vs es) =
      wordEdges (fun i : Fin n => List.replicate i.val true)
        (fun j : Fin m => List.replicate (n+j.val) true) (puzzleEdges p vs es) := by
  have enc (l : List (Node (Fin n) (Fin m) × Node (Fin n) (Fin m))) :
      bitEncode (l.map fun a => (name a.1, name a.2)) =
        wordEdges (fun i : Fin n => List.replicate i.val true)
          (fun j : Fin m => List.replicate (n+j.val) true) l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change edgeWord (bitEncode (name a.1)) (bitEncode (name a.2)) ++
        bitEncode (l.map fun q => (name q.1, name q.2)) = _
      rw [encode_name, encode_name, ih]
      rfl
  exact enc _

private theorem vertexStream_finRange (n : ℕ) :
    vertexStream 0 n = (List.finRange n).flatMap (fun j => vertexWord
      (List.replicate j.val true)) := by
  rw [vertexStream, ← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem emitted_edges {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    bitEncode (namedEdges name (endpoints h) (List.finRange n) (List.finRange es.length)) =
      paletteWord ++ vertexStream 0 n ++ edgeStream n es := by
  rw [bitEncode_namedEdges, vertexStream_finRange, edgeStream, zipIdx_finRange, List.flatMap_map]
  let v (i : Fin n) := List.replicate i.val true
  let e (j : Fin es.length) := List.replicate (n + j.val) true
  have hp : wordEdges v e (paletteEdges.map
      (fun a => (.fixed a.1, .fixed a.2))) = paletteWord := by
    rfl
  have hv (j : Fin n) : wordEdges v e (vertexEdges j) = vertexWord (v j) := by
    rfl
  have he (j : Fin es.length) :
      wordEdges v e (edgeEdges (endpoints h) j) =
        gadgetWord (e j) (List.replicate es[j.val].1 true) (List.replicate es[j.val].2 true) := by
    rfl
  change wordEdges v e (_ ++ _ ++ _) = _
  simp only [List.append_assoc, wordEdges, List.flatMap_append,
    List.flatMap_assoc] at hp hv he ⊢
  rw [hp]
  simp only [hv, he, v, e]

private theorem cubeReduce_correct (n : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = cubicalGraphRecognitionDec (cubeReduce (encodeE n es)) := by
  let hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(h e he).1, (h e he).2.1⟩
  let N : ℕ := countPos (encodeE n es).length
  let E := namedEdges name (endpoints hr) (List.finRange n) (List.finRange es.length)
  have hname : ∀ a : Node (Fin n) (Fin es.length), name a < N :=
    name_lt_count (by have := min_encodeE_length n es; omega)
  have hword :
      cubeReduce (encodeE n es) = bitEncode ((N, E) : CubicalGraphRecognitionInstance) := by
    rw [cubeReduce_words, ← emitted_edges hr]
    change delimit (headerWord (encodeE n es)) ++ bitEncode E =
      delimit (bitEncode N) ++ bitEncode E
    rw [countWord]
    rfl
  have hw : WellFormed (N, E) :=
    puzzle_wellFormed name_injective hname _ (List.nodup_finRange _) (List.nodup_finRange _)
  have hfeas := puzzle_feasible name_injective hname (endpoints hr) (List.finRange n)
    (List.finRange es.length) List.mem_finRange List.mem_finRange
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, hword]
  simp only [cubicalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and,
    and_iff_right hr, colorable_iff_exists_colProper h, proper_iff hr]
  exact hfeas.symm

private noncomputable def colorEmitter : Emitter where
  K := EmitColor.K
  Γ := EmitColor.Γ
  L := EmitColor.Lab
  prog := EmitColor.prog
  start := EmitColor.start
  done := .done
  start_ne_done := by decide
  prog_done := rfl
  cT := .T
  cO := .O
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g := toCol
  noOut := noCol
  B n := 500 * (n + 1) ^ 4
  B_mono _ _ h := by dsimp only; gcongr
  run φ v St hT hO h0 := by
    obtain ⟨v', S', r, h⟩ := EmitColor.run φ [] v St (by simpa using hT) hO h0
    exact ⟨v', S', r, by simpa using h⟩

private theorem poly_reduceCol : IsPolyTime reduceCol := by
  let _ : Fintype colorEmitter.K := inferInstanceAs (Fintype EmitColor.K)
  let _ : Fintype colorEmitter.L := inferInstanceAs (Fintype EmitColor.Lab)
  let _ : ∀ k, Fintype (colorEmitter.Γ k) := fun (k : EmitColor.K) => by
    change Fintype (EmitColor.Γ k)
    cases k <;> infer_instance
  let stackList : List EmitColor.K := [.T, .O, .N, .R, .D, .E, .A, .P, .F, .U, .X, .B, .W]
  have hn : stackList.Nodup := by decide +revert
  have hm (k : EmitColor.K) : k ∈ stackList := by cases k <;> decide +revert
  have h := TokThen.isPolyTime_out colorEmitter stackList hn hm
    (Polynomial.C 500 * (Polynomial.X + 1) ^ 4 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
    (fun n => by
      change 2 * n + 3 + 500 * (n + 1) ^ 4 ≤ _
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)
  have he : TokThen.out colorEmitter = reduceCol := by
    funext x
    unfold TokThen.out reduceCol
    cases Cslib.CookLevin.decodeCNF x <;> rfl
  rwa [he] at h

end Helpers

open Cslib.Complexity.Karp in
/-- **SAT reduces to CUBICAL GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Afrati, Papadimitriou and Papageorgiou (1985). -/
public theorem satDec_polyManyOneRed_cubicalGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cubicalGraphRecognitionDec
    := by
  refine ⟨cubeReduce ∘ reduceCol, poly_reduceCol.comp poly_cubeReduce, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    exact cubeReduce_correct _ _ (fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.1 he))
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    exact cubeReduce_correct _ _ (by decide)

end MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition
