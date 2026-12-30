/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Polynomial-time tests on decoded lists and products

The chain scheduling and trellis verifiers use these rules to compile bounded quantifiers
and field lookups into frame loops. The caller checks decodability separately. In particular,
no bound on the value of a binary number is needed to read an indexed entry with a default.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Decoded

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open FrameLoop

local notation "Bits" => List Bool

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- The raw map must work on every successful decoding, not just on canonical encodings. -/
def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ w a, bitDecode w = some a → bitDecode (g w) = some (f a)

/-- A polynomial-time predicate correct on every successful decoding. -/
def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ w a, bitDecode w = some a → (g w = true ↔ P a)

theorem source : Reads (fun a : α => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun _ _ h => h⟩

theorem fixed (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

theorem Reads.comp {f : α → β} {g : β → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => g (f x)) := by
  obtain ⟨_, ht, et⟩ := hf
  obtain ⟨_, hu, eu⟩ := hg
  exact ⟨_, ht.comp hu, fun w a hw => eu _ _ (et w a hw)⟩

theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun w a hw => (decode_pair_fields (he w a hw)).1⟩

theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun w a hw => (decode_pair_fields (he w a hw)).2⟩

theorem Reads.up {f : α → β} (h : Reads f) : Reads (fun z : α × γ => f z.1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hw => he _ _ (decode_pair_fields hw).1⟩

theorem Reads.getD {f : α → List β} {j : α → ℕ} (hf : Reads f) (hj : Reads j) (d : β) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)),
    fun w a hw => ?_⟩
  have e : decodeNat (k w) = j a := Option.some.inj (ek w a hw)
  dsimp only
  rw [frameLt_decode (eg w a hw), ← e]
  by_cases h : decodeNat (k w) < (f a).length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ h]
    exact frameAt_decode (eg w a hw) h
  · simp [h]

theorem Reads.total {f : α → List ℕ} (h : Reads f) : Reads (fun a => (f a).sum) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, (hg.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun w a hw => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, he w a hw,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

theorem Reads.cons {f : α → ℕ} {l : α → List ℕ} (hf : Reads f) (hl : Reads l) :
    Reads (fun a => f a :: l a) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hl
  exact ⟨_, polyPack hg hk, fun w a hw => by
    simp [decode_list_delimit, eg w a hw, ek w a hw]⟩

theorem Reads.add {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => f a + g a) := by
  simpa using (hf.cons (hg.cons (fixed []))).total

theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (eu w a hw), Option.some.inj (ev w a hw)]⟩

theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (eu w a hw), Option.some.inj (ev w a hw)]⟩

theorem Reads.ltLen {j : α → ℕ} {l : α → List β} (hj : Reads j) (hl : Reads l) :
    Tests (fun a => j a < (l a).length) := by
  obtain ⟨u, hu, eu⟩ := hj
  obtain ⟨v, hv, ev⟩ := hl
  exact ⟨_, polyFrameLt hu hv, fun w a hw => by
    rw [frameLt_decode (ev w a hw), decide_eq_true_eq, Option.some.inj (eu w a hw)]⟩

theorem Reads.lenEq {l : α → List β} {j : α → ℕ} (hl : Reads l) (hj : Reads j) :
    Tests (fun a => (l a).length = j a) := by
  obtain ⟨u, hu, eu⟩ := hj
  obtain ⟨v, hv, ev⟩ := hl
  exact ⟨_, polyFrameCountEq hu hv, fun w a hw => by
    rw [frameCountEq_decode (ev w a hw), decide_eq_true_eq, Option.some.inj (eu w a hw)]⟩

variable {P Q : α → Prop}

theorem Tests.neg (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyNotB hg, fun w a hw => by simp [← he w a hw]⟩

theorem Tests.both (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun w a hw => by
    simp only [Bool.and_eq_true, eu w a hw, ev w a hw]⟩

theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (h.both k.neg).neg

theorem Reads.le {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ≤ g a) := by simpa only [not_lt] using (hg.lt hf).neg

/-- Feeding a test the two raw fields separately is useful both for a loop body and
for the outer instance-certificate pair. -/
theorem Tests.pair {R : α × β → Prop} (h : Tests R) :
    ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {w b : Bits} {a : α} {y : β},
      bitDecode w = some a → bitDecode b = some y → (g (delimit w ++ b) = true ↔ R (a, y)) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g, hg, fun hw hb => he _ _ ?_⟩
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hw, hb]

theorem Reads.all {f : α → List β} (hf : Reads f) {R : α → β → Prop}
    (h : Tests (fun z : α × β => R z.1 z.2)) : Tests (fun a => ∀ y ∈ f a, R a y) := by
  classical
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨u, hu, eu⟩ := h.pair
  refine ⟨_, polyAllF (P := fun c b => u (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) Cslib.Complexity.isPolyTime_id hg,
    fun w a hw => ?_⟩
  rw [allF_decode (eg w a hw) (Q := fun y => decide (R a y)) fun b y hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact eu hw hb]
  simp

theorem Reads.ex {f : α → List β} (hf : Reads f) {R : α → β → Prop}
    (h : Tests (fun z : α × β => R z.1 z.2)) : Tests (fun a => ∃ y ∈ f a, R a y) := by
  simpa only [not_forall, not_not, exists_prop] using
    (hf.all (R := fun a y => ¬R a y) h.neg).neg

end

end Cslib.Complexity.PolynomialEncoding.Decoded
