/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ACGateBridge
public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Moves

/-!
# Gates of a flat circuit and their serial descriptions

In a well-formed flat circuit the value and the depth of a gate are given by the values and the
depths of the gates it references, all taken from the whole circuit. This file records these two
equations, a criterion bounding the depth of a circuit, and the shape of any bitstring that
decodes to the serial description of a gate.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.FlatCircuitGates

open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding
open Cslib.Turing.MultiTapeTM.StackProgram

variable {n : ℕ}

/-- The value of the gate with index `j` of the flat Boolean circuit `C` under the assignment `a` of
its inputs, and `false` when there is no such gate. -/
def gateVal (C : List (ACGate n)) (a : Fin n → Bool) (j : ℕ) : Bool :=
  (circuitEval C a).getD j false

/-- The depth of the gate with index `j` of the flat Boolean circuit `C`, and `0` when there is no
such gate. -/
def gateDep (C : List (ACGate n)) (j : ℕ) : ℕ := (circuitDepths C).getD j 0

private lemma gateValue_congr {vs vs' : List Bool} {a : Fin n → Bool} {g : ACGate n}
    (h : ∀ r ∈ gateInputs g, vs.getD r false = vs'.getD r false) :
    gateValue vs a g = gateValue vs' a g := by
  cases g with
  | var => rfl
  | const => rfl
  | notGate r => simp only [gateValue]; rw [h r (by simp [gateInputs])]
  | andGate l =>
    simp only [gateValue, gateInputs] at h ⊢
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun r hr => by rw [h r hr]
  | orGate l =>
    simp only [gateValue, gateInputs] at h ⊢
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun r => and_congr_right fun hr => by rw [h r hr]
  | modGate m l =>
    simp only [gateValue, gateInputs] at h ⊢
    rw [List.filter_congr h]

private lemma gateDepthOf_congr {ds ds' : List ℕ} {g : ACGate n}
    (h : ∀ r ∈ gateInputs g, ds.getD r 0 = ds'.getD r 0) :
    gateDepthOf ds g = gateDepthOf ds' g := by
  cases g with
  | var => rfl
  | const => rfl
  | notGate r => simp only [gateDepthOf]; rw [h r (by simp [gateInputs])]
  | andGate l => simp only [gateDepthOf, gateInputs] at h ⊢; rw [List.map_congr_left h]
  | orGate l => simp only [gateDepthOf, gateInputs] at h ⊢; rw [List.map_congr_left h]
  | modGate m l => simp only [gateDepthOf, gateInputs] at h ⊢; rw [List.map_congr_left h]

private lemma wellFormed_of_append {C C' : List (ACGate n)} (h : WellFormedCircuit (C ++ C')) :
    WellFormedCircuit C := by
  intro j hj r hr
  have := h j (by simp; omega) r (by rwa [List.getElem_append_left hj])
  exact this

private lemma getD_append_lt {α : Type} (l l' : List α) (d : α) {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_length {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD]

/-- **Values of gates.** In a well-formed flat Boolean circuit `C`, whose gates reference only
earlier gates, the value of the gate with index `j` under an assignment `a` of the inputs is the
value that this gate takes on `a` and on the list of the values of all gates of `C`. -/
theorem gateVal_eq {C : List (ACGate n)} (hC : WellFormedCircuit C) (a : Fin n → Bool) {j : ℕ}
    (hj : j < C.length) : gateVal C a j = gateValue (circuitEval C a) a C[j] := by
  unfold gateVal
  induction C using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton C g ih =>
    rw [circuitEval_append_singleton]
    have hlen : (circuitEval C a).length = C.length := length_circuitEval C a
    by_cases hj' : j < C.length
    · rw [getD_append_lt _ _ _ (by omega), ih (wellFormed_of_append hC) hj',
        List.getElem_append_left hj']
      refine gateValue_congr fun r hr => ?_
      have := wellFormed_of_append hC j hj' r hr
      rw [getD_append_lt _ _ _ (by omega)]
    · obtain rfl : j = C.length := by simp at hj; omega
      have h1 : (C ++ [g])[C.length] = g := by simp
      rw [h1]
      conv_lhs => rw [← hlen, getD_append_length]
      refine gateValue_congr fun r hr => ?_
      have := hC C.length (by simp) r (by rwa [h1])
      rw [getD_append_lt _ _ _ (by omega)]

/-- **Depths of gates.** In a well-formed flat Boolean circuit `C`, whose gates reference only
earlier gates, the depth of the gate with index `j` is the depth that this gate has with respect to
the list of the depths of all gates of `C`. -/
theorem gateDep_eq {C : List (ACGate n)} (hC : WellFormedCircuit C) {j : ℕ}
    (hj : j < C.length) : gateDep C j = gateDepthOf (circuitDepths C) C[j] := by
  unfold gateDep
  induction C using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton C g ih =>
    rw [circuitDepths_append_singleton]
    have hlen : (circuitDepths C).length = C.length := length_circuitDepths C
    by_cases hj' : j < C.length
    · rw [getD_append_lt _ _ _ (by omega), ih (wellFormed_of_append hC) hj',
        List.getElem_append_left hj']
      refine gateDepthOf_congr fun r hr => ?_
      have := wellFormed_of_append hC j hj' r hr
      rw [getD_append_lt _ _ _ (by omega)]
    · obtain rfl : j = C.length := by simp at hj; omega
      have h1 : (C ++ [g])[C.length] = g := by simp
      rw [h1]
      conv_lhs => rw [← hlen, getD_append_length]
      refine gateDepthOf_congr fun r hr => ?_
      have := hC C.length (by simp) r (by rwa [h1])
      rw [getD_append_lt _ _ _ (by omega)]

private lemma le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ List.foldr max 0 l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (by simp)

private lemma foldr_max_le {l : List ℕ} {D : ℕ} (h : ∀ a ∈ l, a ≤ D) : List.foldr max 0 l ≤ D := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The depth of a gate of a flat Boolean circuit is at most the depth of the circuit. -/
lemma gateDep_le_circuitDepth (C : List (ACGate n)) (j : ℕ) : gateDep C j ≤ circuitDepth C := by
  unfold gateDep circuitDepth
  by_cases hj : j < (circuitDepths C).length
  · rw [List.getD, List.getElem?_eq_getElem hj]
    exact le_foldr_max (List.getElem_mem hj)
  · rw [List.getD, List.getElem?_eq_none (by omega)]
    simp

/-- If all gates of a flat Boolean circuit have depth at most `D`, the circuit has depth at most
`D`. -/
lemma circuitDepth_le {C : List (ACGate n)} {D : ℕ} (h : ∀ j < C.length, gateDep C j ≤ D) :
    circuitDepth C ≤ D := by
  refine foldr_max_le fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have := h j (by simpa using hj)
  rwa [gateDep, List.getD, List.getElem?_eq_getElem hj] at this

/-- In a well-formed flat Boolean circuit, whose gates reference only earlier gates, the depth of a
gate is larger than the depth of every gate it references. -/
lemma gateDep_lt {C : List (ACGate n)} (hC : WellFormedCircuit C) {j : ℕ} (hj : j < C.length)
    {r : ℕ} (hr : r ∈ gateInputs C[j]) : gateDep C r < gateDep C j := by
  rw [gateDep_eq hC hj]
  have key : ∀ l : List ℕ, r ∈ l →
      gateDep C r < List.foldr max 0 (l.map fun a => (circuitDepths C).getD a 0) + 1 := by
    intro l hl
    exact Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem hl))
  cases hg : C[j] with
  | var => simp [hg, gateInputs] at hr
  | const => simp [hg, gateInputs] at hr
  | notGate a =>
    simp only [hg, gateInputs, List.mem_singleton] at hr
    subst hr
    simp [gateDepthOf, gateDep]
  | andGate l => simp only [hg, gateInputs] at hr; exact key l hr
  | orGate l => simp only [hg, gateInputs] at hr; exact key l hr
  | modGate m l => simp only [hg, gateInputs] at hr; exact key l hr

/-- The last value in the evaluation of a nonempty flat Boolean circuit `C` under an assignment `a`
of its inputs is the value of its last gate, which has the index `|C| - 1`. -/
lemma getLast?_circuitEval {C : List (ACGate n)} (a : Fin n → Bool) (hC : C ≠ []) :
    (circuitEval C a).getLast? = some (gateVal C a (C.length - 1)) := by
  have hlen : (circuitEval C a).length = C.length := length_circuitEval C a
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hC
  rw [List.getLast?_eq_getElem?, hlen, gateVal, List.getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-! ### Serial descriptions -/

private lemma undelimit_eq_some {s b r : List Bool} (h : undelimit s = some (b, r)) :
    s = delimit b ++ r := by
  induction s using undelimit.induct generalizing b r with
  | case1 rest =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 c input ih =>
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨b', r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [ih h1]
    rfl
  | case3 s h1 h2 =>
    cases s with
    | nil => simp [undelimit] at h
    | cons c s =>
      cases c with
      | false => exact absurd rfl (h1 s)
      | true =>
        cases s with
        | nil => simp [undelimit] at h
        | cons d s => exact absurd rfl (h2 d s)

private lemma undelimitBlocksAux_eq_some {f : ℕ} {s : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocksAux f s = some bs) : s = (bs.map delimit).flatten := by
  induction f generalizing s bs with
  | zero =>
    cases s with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons c s => simp [undelimitBlocksAux] at h
  | succ f ih =>
    cases s with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons c s =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨b, r⟩, h1, bs', h2, rfl⟩ := h
      have h3 : r = (bs'.map delimit).flatten := ih h2
      rw [undelimit_eq_some h1, h3]
      rfl

private lemma mapM_bitDecode_nat {bs : List (List Bool)} {l : List ℕ}
    (h : bs.mapM (bitDecode (α := ℕ)) = some l) : l = bs.map Computability.decodeNat := by
  induction bs generalizing l with
  | nil => simpa using h.symm
  | cons b bs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m, h1, l', h2, rfl⟩ := h
    have : m = Computability.decodeNat b := (Option.some.inj h1).symm
    rw [this, ih h2]
    rfl

/- Decoding a pair: a block for the first component, then the second component. -/
private lemma bitDecode_prod {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (s : List Bool) :
    bitDecode (α := α × β) s = (undelimit s).bind fun p =>
      (bitDecode (α := α) p.1).bind fun a => (bitDecode (α := β) p.2).map fun b => (a, b) := by
  unfold bitDecode MetaMathlibExt.BitstringEncoding.instProd
  dsimp only
  cases undelimit s with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    unfold bitDecode
    cases (MetaMathlibExt.BitstringEncoding.toEncoding (α := α)).decode p.1 <;>
      cases (MetaMathlibExt.BitstringEncoding.toEncoding (α := β)).decode p.2 <;> rfl

/-- **The shape of a gate description.** A bitstring that decodes to a pair of a number `k`, the
kind of a gate, and a list `l` of numbers, its references, consists of the self-delimiting block of
a word that decodes to `k`, followed by the self-delimiting blocks of words that decode to the
members of `l`, one for each of them and in the same order. These words need not be the binary forms
that the encoding of the pair uses. -/
theorem exists_blocks_of_bitDecode {s : List Bool} {k : ℕ} {l : List ℕ}
    (h : bitDecode s = some (k, l)) :
    ∃ (b : List Bool) (bs : List (List Bool)), s = delimit b ++ (bs.map delimit).flatten ∧
      Computability.decodeNat b = k ∧ bs.map Computability.decodeNat = l := by
  rw [bitDecode_prod] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨b, r⟩, h1, k', h2, l', h3, rfl, rfl⟩ := h
  have h2' : Computability.decodeNat b = k' := Option.some.inj h2
  have h3' : (undelimitBlocks r).bind (·.mapM (bitDecode (α := ℕ))) = some l' := h3
  obtain ⟨bs, h5, h6⟩ := Option.bind_eq_some_iff.mp h3'
  refine ⟨b, bs, ?_, h2', (mapM_bitDecode_nat h6).symm⟩
  rw [undelimit_eq_some h1]
  congr 1
  exact undelimitBlocksAux_eq_some h5

end Cslib.Complexity.FlatCircuitGates
