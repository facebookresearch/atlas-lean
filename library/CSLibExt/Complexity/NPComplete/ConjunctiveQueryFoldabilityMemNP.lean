/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Conjunctive query foldability belongs to NP

The number of variables is given in binary. Instead of listing an image for every variable,
record the substitution on the terms occurring in the first query. Check both inclusions of
atom sets by matching arguments in order, consulting the same functional table throughout.
Unused variables can stay fixed.

For the time bound we compose tests on decoded fields. Each test works on every representation
of its argument, so the nested list scans need not canonicalise their inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private abbrev Input := ConjunctiveQueryFoldabilityInstance
private abbrev Term := ℕ × ℕ
private abbrev Atom := ℕ × List Term
private abbrev Table := List (Term × Term)

/-! ## A substitution restricted to the terms of one query -/

private def Valid (i : Input) (t : Table) : Prop :=
  ∀ p ∈ t, IsTerm i.1 i.2.2.1 i.2.2.2.1 p.2 ∧ ∀ q ∈ t, p.1 = q.1 → p.2 = q.2

private def Sends (t : Table) (a b : Atom) : Prop :=
  a.1 = b.1 ∧ List.Forall₂ (fun u v => (u.1 = 2 ∨ u = v) ∧ (u, v) ∈ t) a.2 b.2

private def Accepts (i : Input) (t : Table) : Prop :=
  WellFormed i ∧ Valid i t ∧ i.2.2.2.2.1.1 = i.2.2.2.2.2.1 ∧
    (∀ a ∈ i.2.2.2.2.1.2, ∃ b ∈ i.2.2.2.2.2.2, Sends t a b) ∧
    (∀ b ∈ i.2.2.2.2.2.2, ∃ a ∈ i.2.2.2.2.1.2, Sends t a b)

private theorem Valid.extend {i : Input} {t : Table} (ht : Valid i t) :
    ∃ σ : ℕ → Term, (∀ k < i.2.2.2.1, IsTerm i.1 i.2.2.1 i.2.2.2.1 (σ k)) ∧
      ∀ a b, Sends t a b → (a.1, a.2.map (subst σ)) = b := by
  have row (k : ℕ) : ∃ v : Term, (k < i.2.2.2.1 → IsTerm i.1 i.2.2.1 i.2.2.2.1 v) ∧
      ∀ w, ((2, k), w) ∈ t → v = w := by
    by_cases h : ∃ w, ((2, k), w) ∈ t
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ => (ht _ hv).1, fun _ hw => (ht _ hv).2 _ hw rfl⟩
    · exact ⟨(2, k), fun hk => .inr (.inr ⟨rfl, hk⟩), fun w hw => (h ⟨w, hw⟩).elim⟩
  choose σ hσ hrow using row
  refine ⟨σ, hσ, fun a b hab => Prod.ext hab.1 ?_⟩
  change a.2.map (subst σ) = b.2
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  refine hab.2.imp fun u v h => ?_
  by_cases hu : u.1 = 2
  · rw [subst, ite_eq_left hu]
    exact hrow _ v (by rw [← hu]; exact h.2)
  · rw [subst, ite_eq_right hu]
    exact h.1.resolve_left hu

private theorem Accepts.sound {i : Input} {t : Table} (h : Accepts i t) :
    WellFormed i ∧ ConjunctiveQueryFoldabilityFeasible i := by
  obtain ⟨hw, ht, hd, hf, hb⟩ := h
  obtain ⟨σ, hσ, hs⟩ := ht.extend
  refine ⟨hw, σ, hσ, hd, ?_⟩
  ext b
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hac⟩ := hf a ha
    rwa [hs a c hac]
  · intro hb'
    obtain ⟨a, ha, hab⟩ := hb b hb'
    exact ⟨a, ha, hs a b hab⟩

private def traceTable (i : Input) (σ : ℕ → Term) : Table :=
  (i.2.2.2.2.1.2.flatMap Prod.snd).map fun u => (u, subst σ u)

private theorem trace_valid {i : Input} (hw : WellFormed i) {σ : ℕ → Term}
    (hσ : ∀ k < i.2.2.2.1, IsTerm i.1 i.2.2.1 i.2.2.2.1 (σ k)) :
    Valid i (traceTable i σ) := by
  simp only [Valid, traceTable, List.forall_mem_map, List.forall_mem_flatMap]
  intro a ha u hu
  refine ⟨?_, fun _ _ _ _ e => congrArg (subst σ) e⟩
  have ht := ((hw.2.1.2 a ha).2.2 u hu).1
  unfold subst
  split
  · apply hσ
    unfold IsTerm at ht
    omega
  · exact ht

private theorem trace_complete {i : Input} (hw : WellFormed i) {σ : ℕ → Term}
    (hσ : ∀ k < i.2.2.2.1, IsTerm i.1 i.2.2.1 i.2.2.2.1 (σ k))
    (hd : i.2.2.2.2.1.1 = i.2.2.2.2.2.1)
    (he : (i.2.2.2.2.1.2.map fun a => (a.1, a.2.map (subst σ))).toFinset =
      i.2.2.2.2.2.2.toFinset) : Accepts i (traceTable i σ) := by
  have sends (a : Atom) (ha : a ∈ i.2.2.2.2.1.2) :
      Sends (traceTable i σ) a (a.1, a.2.map (subst σ)) := by
    refine ⟨rfl, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ?_)⟩
    intro u hu
    refine ⟨?_, List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨a, ha, hu⟩, rfl⟩⟩
    by_cases h : u.1 = 2
    · exact Or.inl h
    · exact Or.inr (by rw [subst, ite_eq_right h])
  refine ⟨hw, trace_valid hw hσ, hd, fun a ha => ⟨_, ?_, sends a ha⟩, fun b hb => ?_⟩
  · rw [← List.mem_toFinset, ← he, List.mem_toFinset]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  · rw [← List.mem_toFinset, ← he, List.mem_toFinset] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, sends a ha⟩

/-! ## Size on arbitrary decodable inputs -/

private theorem trace_bound {i : Input} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : ℕ → Term}
    (hσ : ∀ k < i.2.2.2.1, IsTerm i.1 i.2.2.1 i.2.2.2.1 (σ k)) :
    (bitEncode (traceTable i σ)).length ≤ x.length * (6 * x.length + 39) := by
  obtain ⟨hd, h₁⟩ := decode_pair_fields hx
  obtain ⟨_, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hx', h₃⟩ := decode_pair_fields h₂
  obtain ⟨hy, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hq, _⟩ := decode_pair_fields h₄
  obtain ⟨_, ha⟩ := decode_pair_fields hq
  have len (s : List Bool) : (firstFrame s).length ≤ s.length := by
    have := length_frames s
    omega
  have l₁ := length_afterFrame_le x
  have l₂ := (length_afterFrame_le _).trans l₁
  have l₃ := (length_afterFrame_le _).trans l₂
  have l₄ := (length_afterFrame_le _).trans l₃
  have count : (traceTable i σ).length ≤ x.length := by
    rw [traceTable, List.length_map, List.length_flatMap]
    exact (sum_le_of_decode (fun a : Atom => a.2.length)
      (fun _ _ h => decoded_snd_list_length_le h) ha).trans
        ((length_afterFrame_le _).trans ((len _).trans l₄))
  have bound {s : List Bool} {n : ℕ} (h : bitDecode s = some n) (hs : s.length ≤ x.length) :
      n.size ≤ x.length + 1 := by
    rw [← (Option.some.inj h : decodeNat s = n)]
    exact (size_decodeNat_le s).trans (Nat.succ_le_succ hs)
  have term {u : Term} (hu : IsTerm i.1 i.2.2.1 i.2.2.2.1 u) :
      (bitEncode u).length ≤ x.length + 6 := by
    have htag : u.1.size ≤ 2 := Nat.size_le.mpr (by unfold IsTerm at hu; omega)
    have hval : u.2.size ≤ x.length + 1 := by
      rcases hu with h | h | h
      · exact (Nat.size_le_size h.2.le).trans (bound hd (len x))
      · exact (Nat.size_le_size h.2.le).trans (bound hx' ((len _).trans l₂))
      · exact (Nat.size_le_size h.2.le).trans (bound hy ((len _).trans l₃))
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have sizes : ∀ p ∈ traceTable i σ, (bitEncode p).length ≤ 3 * x.length + 19 := by
    intro p hp
    have hs := term ((trace_valid hw hσ p hp).1)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, ha', hu'⟩ := List.mem_flatMap.mp hu
    have hu := term (((hw.2.1.2 a ha').2.2 u hu').1)
    rw [length_bitEncode_prod]
    dsimp only at hs ⊢
    omega
  refine (length_encode_list_le _ _ sizes).trans ?_
  exact Nat.mul_le_mul count (by omega)

/-! ## Polynomial-time checks on queries and table entries -/

section Tests

variable {X : Type} [BitstringEncoding X]

private theorem checksTermEq {f g : X → Term} (hf : Reads f) (hg : Reads g) :
    Checks (fun x => f x = g x) := by
  simp only [Prod.ext_iff]
  exact (Checks.eq hf.fst hg.fst).and (Checks.eq hf.snd hg.snd)

private theorem checksTerm {i : X → Input} {u : X → Term} (hi : Reads i) (hu : Reads u) :
    Checks (fun x => IsTerm (i x).1 (i x).2.2.1 (i x).2.2.2.1 (u x)) := by
  unfold IsTerm
  apply Checks.or ((Checks.eq hu.fst (Reads.const 0)).and (Checks.lt hu.snd hi.fst))
  apply Checks.or ((Checks.eq hu.fst (Reads.const 1)).and (Checks.lt hu.snd hi.snd.snd.fst))
  exact (Checks.eq hu.fst (Reads.const 2)).and (Checks.lt hu.snd hi.snd.snd.snd.fst)

private theorem checksQuery {i : X → Input} {q : X → ConjunctiveQuery}
    (hi : Reads i) (hq : Reads q) :
    Checks (fun x => IsQuery (i x).1 (i x).2.1 (i x).2.2.1 (i x).2.2.2.1 (q x)) := by
  unfold IsQuery
  apply Checks.and (Checks.all hq.fst (Checks.lt Reads.self.snd hi.snd.snd.fst.lift))
  apply Checks.all hq.snd
  have ha := (Reads.self (α := X × Atom)).snd
  have hr := hi.snd.fst.lift (γ := Atom)
  apply Checks.and (Decoded.Reads.ltLen ha.fst hr)
  apply Checks.and (Checks.lengthEq ha.snd (Decoded.Reads.getD hr ha.fst (0, [])).left)
  apply Checks.all ha.snd
  apply Checks.and (checksTerm hi.lift.lift Reads.self.snd)
  exact (Checks.eq Reads.self.snd.fst (Reads.const 1)).imp
    (Checks.mem Reads.self.snd.snd hq.fst.lift.lift)

private theorem checksWellFormed {i : X → Input} (hi : Reads i) :
    Checks (fun x => WellFormed (i x)) := by
  unfold WellFormed
  apply Checks.and
  · apply Checks.all hi.snd.fst
    apply Checks.all Reads.self.snd.snd
    apply Checks.and (Checks.lengthEq Reads.self.snd Reads.self.fst.snd.fst)
    exact Checks.all Reads.self.snd (Checks.lt Reads.self.snd hi.fst.lift.lift.lift)
  exact (checksQuery hi hi.snd.snd.snd.snd.fst).and (checksQuery hi hi.snd.snd.snd.snd.snd)

private theorem checksValid {i : X → Input} {t : X → Table} (hi : Reads i) (ht : Reads t) :
    Checks (fun x => Valid (i x) (t x)) := by
  unfold Valid
  apply Checks.all ht
  apply Checks.and (checksTerm hi.lift Reads.self.snd.snd)
  apply Checks.all ht.lift
  exact (checksTermEq Reads.self.fst.snd.fst Reads.self.snd.fst).imp
    (checksTermEq Reads.self.fst.snd.snd Reads.self.snd.snd)

private theorem checksSends {t : X → Table} {a b : X → Atom} (ht : Reads t) (ha : Reads a)
    (hb : Reads b) : Checks (fun x => Sends (t x) (a x) (b x)) := by
  unfold Sends
  apply Checks.and (Checks.eq ha.fst hb.fst)
  apply BusRouting.Reads.zip ha.snd hb.snd
  apply Checks.and ((Checks.eq Reads.self.snd.fst.fst (Reads.const 2)).or
    (checksTermEq Reads.self.snd.fst Reads.self.snd.snd))
  have h := Checks.any (p := fun z p => z.2.1 = p.1 ∧ z.2.2 = p.2)
    (ht.lift (γ := Term × Term))
    ((checksTermEq Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (checksTermEq Reads.self.fst.snd.snd Reads.self.snd.snd))
  simpa [← Prod.ext_iff] using h

end Tests

private theorem testAcceptance : Checks (fun z : Input × Table => Accepts z.1 z.2) := by
  have hi := (Reads.self (α := Input × Table)).fst
  have ht := (Reads.self (α := Input × Table)).snd
  have ha := hi.snd.snd.snd.snd.fst
  have hb := hi.snd.snd.snd.snd.snd
  unfold Accepts
  apply Checks.and (checksWellFormed hi)
  apply Checks.and (checksValid hi ht)
  apply Checks.and
  · rw [← List.forall₂_eq_eq_eq (α := ℕ)]
    apply BusRouting.Reads.zip ha.fst hb.fst
    exact Checks.eq Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · apply Checks.all ha.snd
    apply Checks.any hb.snd.lift
    exact checksSends ht.lift.lift Reads.self.fst.snd Reads.self.snd
  · apply Checks.all hb.snd
    apply Checks.any ha.snd.lift
    exact checksSends ht.lift.lift Reads.self.snd Reads.self.fst.snd

/-- **CONJUNCTIVE QUERY FOLDABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem conjunctiveQueryFoldability_mem_NP :
    conjunctiveQueryFoldabilityDec ∈ Cslib.Complexity.NP := by
  have hi : PolyDecodable Input := by
    unfold Input ConjunctiveQueryFoldabilityInstance ConjunctiveQuery
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have ht := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_checks (check := Accepts)
    (good := fun i => WellFormed i ∧ ConjunctiveQueryFoldabilityFeasible i)
    hi (polyDecodable_list (polyDecodable_prod ht ht))
    (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 39)) (fun x => ?_)
    testAcceptance (fun _ _ h => h.sound) ?_
  · cases hx : bitDecode (α := Input) x <;> simp [conjunctiveQueryFoldabilityDec, hx]
  · rintro x i hx ⟨hw, σ, hσ, hd, he⟩
    exact ⟨traceTable i σ, trace_complete hw hσ hd he, by simpa using trace_bound hx hw hσ⟩

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
