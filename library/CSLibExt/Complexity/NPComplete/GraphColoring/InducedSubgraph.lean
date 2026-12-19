/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Copy
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Testing for a fixed induced subgraph without isolated vertices

The vertex count of a GRAPH COLORING instance is binary, so even one loop over the vertex set
could take exponential time. Instead, for each vertex of the pattern graph we try both ends of
all listed edges. A pattern with no isolated vertices loses no embeddings this way. The number
of nested loops depends only on the pattern, not on the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- The input `s` carries both the edge list `E s` and any vertex choices made so far.
-- The test must run in polynomial time even when the edge list fails to decode.
private def Test (E : Bits → Bits) (P : Bits → Edges → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s es, bitDecode (E s) = some es → (t s = true ↔ P s es)

namespace Test

variable {E : Bits → Bits} {P Q : Bits → Edges → Prop}

private theorem congr (h : Test E P) (he : ∀ s es, P s es ↔ Q s es) : Test E Q := by
  obtain ⟨t, ht, hspec⟩ := h
  exact ⟨t, ht, fun s es hd => (hspec s es hd).trans (he s es)⟩

private theorem and (hp : Test E P) (hq : Test E Q) : Test E fun s es => P s es ∧ Q s es := by
  obtain ⟨p, hp, h₁⟩ := hp
  obtain ⟨q, hq, h₂⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun s es hd => by
    rw [Bool.and_eq_true, h₁ s es hd, h₂ s es hd]⟩

private theorem or (hp : Test E P) (hq : Test E Q) : Test E fun s es => P s es ∨ Q s es := by
  obtain ⟨p, hp, h₁⟩ := hp
  obtain ⟨q, hq, h₂⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun s es hd => by
    rw [Bool.or_eq_true, h₁ s es hd, h₂ s es hd]⟩

private theorem neg (hp : Test E P) : Test E fun s es => ¬ P s es := by
  obtain ⟨p, hp, h₁⟩ := hp
  exact ⟨_, polyNotB hp, fun s es hd => by simp [← h₁ s es hd]⟩

private theorem iff_const (hp : Test E P) (A : Prop) : Test E fun s es => P s es ↔ A := by
  by_cases h : A
  · exact hp.congr fun _ _ => by simp [h]
  · exact hp.neg.congr fun _ _ => by simp [h]

private theorem finite {α : Type} [Finite α] {R : α → Bits → Edges → Prop}
    (h : ∀ a, Test E (R a)) : Test E fun s es => ∀ a, R a s es := by
  classical
  let := Fintype.ofFinite α
  suffices ∀ S : Finset α, Test E fun s es => ∀ a ∈ S, R a s es by
    exact (this Finset.univ).congr fun _ _ => by simp
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_, polyNatEq (polyConst []) (polyConst []), fun _ _ _ => by simp⟩
  | @insert a S _ ih => exact ((h a).and ih).congr fun _ _ => by simp

private theorem eq {U V : Bits → Bits} (hu : IsPolyTime U) (hv : IsPolyTime V) :
    Test E fun s _ => decodeNat (U s) = decodeNat (V s) :=
  ⟨_, polyNatEq hu hv, fun _ _ _ => decide_eq_true_iff⟩

-- Append a raw edge to the framed old input. The inner test can still access the old input
-- with `firstFrame`, and can read the two new numbers out of `afterFrame`.
private theorem existsEdge (he : IsPolyTime E) (R : Bits → Edges → ℕ → ℕ → Prop)
    (h : Test (E ∘ firstFrame) fun s es => R (firstFrame s) es
      (decodeNat (firstFrame (afterFrame s))) (decodeNat (afterFrame (afterFrame s)))) :
    Test E fun s es => ∃ e ∈ es, R s es e.1 e.2 := by
  classical
  obtain ⟨t, ht, hspec⟩ := h
  have hid : IsPolyTime (fun s : Bits => s) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  refine ⟨_, polyAnyF (P := fun c b => t (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid he, ?_⟩
  intro s es hd
  rw [anyF_decode hd (Q := fun e => decide (R s es e.1 e.2)), List.any_eq_true]
  · simp
  · intro b e hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    have hu : decodeNat (firstFrame b) = e.1 := Option.some.inj h₁
    have hv : decodeNat (afterFrame b) = e.2 := Option.some.inj h₂
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hspec _ es (by simp [hd])]
    simp only [firstFrame_delimit, afterFrame_delimit, hu, hv]

private theorem listed (he : IsPolyTime E) {U V : Bits → Bits} (hu : IsPolyTime U)
    (hv : IsPolyTime V) : Test E fun s es => (decodeNat (U s), decodeNat (V s)) ∈ es := by
  have h := existsEdge he (fun s _ u v => u = decodeNat (U s) ∧ v = decodeNat (V s))
    ((eq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp hu)).and
      (eq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hv)))
  exact h.congr fun s es => by simp [Prod.exists]

end Test

private def endpoint (es : Edges) (v : ℕ) : Prop := ∃ e ∈ es, v = e.1 ∨ v = e.2

private def fits {α : Type} (H : SimpleGraph α) (es : Edges) (f : α → ℕ) : Prop :=
  ∀ u v, (f u = f v ↔ u = v) ∧
    ((f u ≠ f v ∧ ((f u, f v) ∈ es ∨ (f v, f u) ∈ es)) ↔ H.Adj u v)

private theorem testFits {α : Type} [Finite α] (H : SimpleGraph α) {E : Bits → Bits}
    (he : IsPolyTime E) (V : α → Bits → Bits) (hv : ∀ a, IsPolyTime (V a)) :
    Test E fun s es => fits H es (fun a => decodeNat (V a s)) := by
  unfold fits
  refine Test.finite fun u => Test.finite fun v => ?_
  have h := Test.eq (E := E) (hv u) (hv v)
  exact (h.iff_const (u = v)).and ((h.neg.and ((Test.listed he (hv u) (hv v)).or
    (Test.listed he (hv v) (hv u)))).iff_const (H.Adj u v))

-- `S` is the set of vertices still to assign. Outside it, `V` records the choices already made.
private theorem testAssignments {α : Type} [Finite α] (H : SimpleGraph α) (S : Finset α)
    {E : Bits → Bits} (he : IsPolyTime E) (V : α → Bits → Bits) (hv : ∀ a, IsPolyTime (V a)) :
    Test E fun s es => ∃ f : α → ℕ, (∀ a ∈ S, endpoint es (f a)) ∧
      (∀ a ∉ S, f a = decodeNat (V a s)) ∧ fits H es f := by
  classical
  induction S using Finset.induction_on generalizing E V with
  | empty =>
    refine (testFits H he V hv).congr fun s es => ⟨fun h => ⟨_, by simp, fun _ _ => rfl, h⟩, ?_⟩
    rintro ⟨f, -, hf, h⟩
    rwa [show (fun a => decodeNat (V a s)) = f from funext fun a => (hf a (by simp)).symm]
  | @insert a S ha ih =>
    let R (s : Bits) (es : Edges) (x : ℕ) := ∃ f : α → ℕ, (∀ b ∈ S, endpoint es (f b)) ∧
      (∀ b ∉ S, f b = if b = a then x else decodeNat (V b s)) ∧ fits H es f
    have step (U : Bits → Bits) (hu : IsPolyTime U) :
        Test (E ∘ firstFrame) fun s es => R (firstFrame s) es (decodeNat (U s)) := by
      refine (ih (polyFirstFrame.comp he) (fun b => if b = a then U else V b ∘ firstFrame)
        (fun b => by split <;> [exact hu; exact polyFirstFrame.comp (hv b)])).congr ?_
      intro s es
      simp only [R, ite_apply, Function.comp_apply, apply_ite decodeNat]
    refine (Test.existsEdge he (fun s es x y => R s es x ∨ R s es y)
      ((step _ (polyAfterFrame.comp polyFirstFrame)).or
        (step _ (polyAfterFrame.comp polyAfterFrame)))).congr ?_
    intro s es
    constructor
    · rintro ⟨e, hem, h⟩
      have aux (x : ℕ) (hx : endpoint es x) (hr : R s es x) :
          ∃ f : α → ℕ, (∀ b ∈ insert a S, endpoint es (f b)) ∧
            (∀ b ∉ insert a S, f b = decodeNat (V b s)) ∧ fits H es f := by
        obtain ⟨f, hf, hg, hfit⟩ := hr
        refine ⟨f, ?_, ?_, hfit⟩
        · rw [Finset.forall_mem_insert]
          exact ⟨by simpa [hg a ha] using hx, hf⟩
        · intro b hb
          simp only [Finset.mem_insert, not_or] at hb
          rw [hg b hb.2, ite_eq_right hb.1]
      exact h.elim (aux _ ⟨e, hem, Or.inl rfl⟩) (aux _ ⟨e, hem, Or.inr rfl⟩)
    · rintro ⟨f, hf, hg, hfit⟩
      have hr : R s es (f a) := by
        refine ⟨f, fun b hb => hf b (Finset.mem_insert_of_mem hb), ?_, hfit⟩
        intro b hb
        split
        · subst b; rfl
        · rename_i hba
          exact hg b (by simp [hb, hba])
      obtain ⟨e, hem, h | h⟩ := hf a (Finset.mem_insert_self a S)
      · exact ⟨e, hem, Or.inl (h ▸ hr)⟩
      · exact ⟨e, hem, Or.inr (h ▸ hr)⟩

private theorem fits_iff {α : Type} (H : SimpleGraph α) (hH : ∀ a, ∃ b, H.Adj a b)
    (i : GraphColoringInstance) (hw : WellFormed i) :
    (∃ f : α → ℕ, (∀ a, endpoint i.2.1 (f a)) ∧ fits H i.2.1 f) ↔ H.IsIndContained (Graph i) := by
  constructor
  · rintro ⟨f, hf, hfit⟩
    have bound (a : α) : f a < i.1 := by
      obtain ⟨e, he, h | h⟩ := hf a
      · exact h.symm ▸ (hw.2 e he).1
      · exact h.symm ▸ (hw.2 e he).2.1
    refine ⟨⟨⟨fun a => ⟨f a, bound a⟩, fun a b h => (hfit a b).1.mp (congrArg Fin.val h)⟩,
      ?_⟩⟩
    intro u v
    change (Graph i).Adj ⟨f u, bound u⟩ ⟨f v, bound v⟩ ↔ H.Adj u v
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.mk.injEq] using (hfit u v).2
  · rintro ⟨g⟩
    refine ⟨fun a => (g a).val, ?_, ?_⟩
    · intro a
      obtain ⟨b, hab⟩ := hH a
      have h : (Graph i).Adj (g a) (g b) := g.map_rel_iff.mpr hab
      rcases h.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · intro a b
      refine ⟨Fin.val_inj.trans g.injective.eq_iff, ?_⟩
      simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
        Fin.val_inj] using (g.map_rel_iff : (Graph i).Adj (g a) (g b) ↔ H.Adj a b)

/-- For every fixed finite simple graph `H` without isolated vertices, there is a polynomial-time
Boolean test on bit strings that, on every encoding of a well-formed GRAPH COLORING instance,
detects whether its graph contains `H` as an induced subgraph. The test need not recognize
malformed inputs.

Source: derived here. -/
public theorem exists_isPolyTime_isIndContained {α : Type} [Finite α] (H : SimpleGraph α)
    (hH : ∀ a, ∃ b, H.Adj a b) :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x (i : GraphColoringInstance),
      bitDecode x = some i → WellFormed i → (t x = true ↔ H.IsIndContained (Graph i)) := by
  let := Fintype.ofFinite α
  obtain ⟨t, ht, h⟩ := testAssignments H Finset.univ (polyAfterFrame.comp polyFirstFrame)
    (fun _ _ => []) (fun _ => polyConst [])
  refine ⟨t, ht, ?_⟩
  intro x i hd hw
  have he := (decode_pair_fields (decode_pair_fields hd).2).1
  rw [h x i.2.1 he, ← fits_iff H hH i hw]
  simp

end MetaMathlibExt.Complexity.NPComplete.GraphColoring
