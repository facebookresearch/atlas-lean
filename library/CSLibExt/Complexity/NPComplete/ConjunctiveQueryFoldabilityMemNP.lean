/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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

private theorem trace_bound {i : Input} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : ℕ → Term}
    (hσ : ∀ k < i.2.2.2.1, IsTerm i.1 i.2.2.1 i.2.2.2.1 (σ k)) :
    (bitEncode (traceTable i σ)).length ≤ x.length * (6 * x.length + 39) := by
  obtain ⟨hd, h₁⟩ := decode_pair_fields hx
  obtain ⟨_, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hx', h₃⟩ := decode_pair_fields h₂
  obtain ⟨hy, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hq, _⟩ := decode_pair_fields h₄
  obtain ⟨_, ha⟩ := decode_pair_fields hq
  have len (s : Bits) : (firstFrame s).length ≤ s.length := by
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
  have bound {s : Bits} {n : ℕ} (h : bitDecode s = some n) (hs : s.length ≤ x.length) :
      n.size ≤ x.length + 1 := by
    have e : decodeNat s = n := Option.some.inj h
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, e,
      BinaryNatEncoding.length_encodeNat] at hn
    exact hn.trans (Nat.succ_le_succ hs)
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
  have sizes : ∀ p ∈ traceTable i σ, (delimit (bitEncode p)).length ≤ 6 * x.length + 39 := by
    intro p hp
    have hs := term ((trace_valid hw hσ p hp).1)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, ha', hu'⟩ := List.mem_flatMap.mp hu
    have hu := term (((hw.2.1.2 a ha').2.2 u hu').1)
    change (bitEncode (subst σ u)).length ≤ _ at hs
    change (delimit (delimit (bitEncode u) ++ bitEncode (subst σ u))).length ≤ _
    rw [length_delimit, List.length_append, length_delimit]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right (6 * x.length + 39) count)
  generalize traceTable i σ = t at sizes ⊢
  induction t with
  | nil => exact Nat.zero_le _
  | cons p t ih =>
    change (delimit (bitEncode p) ++ bitEncode t).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm (t.length * _)]
    exact Nat.add_le_add (sizes p (by simp)) (ih fun q hq => sizes q (by simp [hq]))

/-! ## Polynomial tests under nested quantifiers

The context `X` contains the original input and the currently bound variables. Quantifying over
one list extends it to `X × A`; comparing two argument lists extends it to `X × A × B`.
-/

section Tests

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Reads (f : X → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests (P : X → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ P x)

private theorem contextReads : Reads (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.left {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨r, hr, e⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun s x h => (decode_pair_fields (e s x h)).1⟩

private theorem Reads.right {f : X → A × B} (hf : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨r, hr, e⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun s x h => (decode_pair_fields (e s x h)).2⟩

private theorem Reads.under {f : X → A} (hf : Reads f) : Reads (fun x : X × B => f x.1) := by
  obtain ⟨r, hr, e⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ h => e _ _ (decode_pair_fields h).1⟩

private theorem Tests.congr {P Q : X → Prop} (hp : Tests P) (e : ∀ x, P x ↔ Q x) : Tests Q := by
  rwa [show Q = P from funext fun x => propext (e x).symm]

private theorem Tests.both {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun s x h => by simp [ep s x h, eq s x h]⟩

private theorem Tests.either {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun s x h => by simp [ep s x h, eq s x h]⟩

private theorem Tests.implies {P Q : X → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun x => P x → Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  refine ⟨_, combine (fun a b => !a || b) hp hq, fun s x h => ?_⟩
  simp only [← ep s x h, ← eq s x h]
  cases p s <;> simp

private theorem Reads.natEq {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x = g x) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨_, polyNatEq hr ht, fun s x h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f x from Option.some.inj (er s x h),
    show decodeNat (t s) = g x from Option.some.inj (et s x h)]

private theorem Reads.lt {f g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x < g x) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨_, polyNatLt hr ht, fun s x h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f x from Option.some.inj (er s x h),
    show decodeNat (t s) = g x from Option.some.inj (et s x h)]

private theorem Reads.tag {f : X → ℕ} (hf : Reads f) (k : ℕ) : Tests (fun x => f x = k) :=
  hf.natEq ⟨_, polyConst (bitEncode k), fun _ _ _ => bitDecode_bitEncode k⟩

private theorem Reads.termEq {f g : X → Term} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => f x = g x) :=
  ((hf.left.natEq hg.left).both (hf.right.natEq hg.right)).congr fun _ => Prod.ext_iff.symm

private theorem Reads.count {f : X → List A} {g : X → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun x => (f x).length = g x) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  refine ⟨_, polyFrameCountEq ht hr, fun s x h => ?_⟩
  rw [frameCountEq_decode (er s x h), decide_eq_true_eq,
    show decodeNat (t s) = g x from Option.some.inj (et s x h)]

private theorem Reads.every {f : X → List A} {P : X → A → Prop} (hf : Reads f)
    (hp : Tests (fun z : X × A => P z.1 z.2)) : Tests (fun x => ∀ a ∈ f x, P x a) := by
  classical
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨p, hp, ep⟩ := hp
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := fun c b => p (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hp) hid hr, fun s x h => ?_⟩
  rw [allF_decode (er s x h) (Q := fun a => decide (P x a)) ?_]
  · simp
  · intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ep _ (x, a) (by simp [bitDecode_prod_eq, undelimit_delimit, h, hb])

private theorem Reads.someMem {f : X → List A} {P : X → A → Prop} (hf : Reads f)
    (hp : Tests (fun z : X × A => P z.1 z.2)) : Tests (fun x => ∃ a ∈ f x, P x a) := by
  classical
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨p, hp, ep⟩ := hp
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAnyF (P := fun c b => p (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hp) hid hr, fun s x h => ?_⟩
  rw [anyF_decode (er s x h) (Q := fun a => decide (P x a)) ?_]
  · simp
  · intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ep _ (x, a) (by simp [bitDecode_prod_eq, undelimit_delimit, h, hb])

private theorem Reads.along {f : X → List A} {g : X → List B} {P : X → A → B → Prop}
    (hf : Reads f) (hg : Reads g) (hp : Tests (fun z : X × A × B => P z.1 z.2.1 z.2.2)) :
    Tests (fun x => List.Forall₂ (P x) (f x) (g x)) := by
  classical
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hg
  obtain ⟨p, hp, ep⟩ := hp
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAll2 (P := fun c a b => p (delimit c ++ (delimit a ++ b)))
    ((polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp hp) hid hr ht, fun s x h => ?_⟩
  rw [all2_decode (er s x h) (et s x h) (Q := fun a b => decide (P x a b)) ?_]
  · simp [List.forall₂_iff_zip, Prod.forall]
  · intro u v a b hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ep _ (x, a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, h, hu, hv])

/-! ## Applying the tests to queries and table entries -/

private theorem Reads.arity {r : X → List (ℕ × List (List ℕ))} {a : X → Atom}
    (hr : Reads r) (ha : Reads a) : Tests (fun x => (a x).1 < (r x).length ∧
      (a x).2.length = ((r x).getD (a x).1 (0, [])).1) := by
  obtain ⟨rels, hrels, er⟩ := hr
  obtain ⟨idx, hidx, ej⟩ := ha.left
  obtain ⟨args, hargs, ea⟩ := ha.right
  refine ⟨_, combine Bool.and (polyFrameLt hidx hrels)
    (polyFrameCountEq ((polyFrameAt hidx hrels).comp polyFirstFrame) hargs), fun s x h => ?_⟩
  have e : decodeNat (idx s) = (a x).1 := Option.some.inj (ej s x h)
  simp only [Bool.and_eq_true, frameLt_decode (er s x h), frameCountEq_decode (ea s x h),
    decide_eq_true_eq, Function.comp_apply, ← e]
  apply and_congr_right
  intro hlt
  rw [List.getD_eq_getElem _ _ hlt]
  have hd := (decode_pair_fields (frameAt_decode (er s x h) hlt)).1
  rw [show decodeNat (firstFrame (frameAt (idx s) (rels s))) = _ from Option.some.inj hd]
  rfl

private theorem Reads.term {i : X → Input} {u : X → Term} (hi : Reads i) (hu : Reads u) :
    Tests (fun x => IsTerm (i x).1 (i x).2.2.1 (i x).2.2.2.1 (u x)) :=
  ((hu.left.tag 0).both (hu.right.lt hi.left)).either
    (((hu.left.tag 1).both (hu.right.lt hi.right.right.left)).either
      ((hu.left.tag 2).both (hu.right.lt hi.right.right.right.left)))

private theorem Reads.query {i : X → Input} {q : X → ConjunctiveQuery}
    (hi : Reads i) (hq : Reads q) :
    Tests (fun x => IsQuery (i x).1 (i x).2.1 (i x).2.2.1 (i x).2.2.2.1 (q x)) := by
  unfold IsQuery
  refine Tests.both (hq.left.every ?_) (hq.right.every ?_)
  · exact contextReads.right.lt hi.right.right.left.under
  · simp only [← and_assoc]
    refine Tests.both (hi.right.left.under.arity contextReads.right)
      (contextReads.right.right.every ?_)
    refine Tests.both (hi.under.under.term contextReads.right)
      ((contextReads.right.left.tag 1).implies ?_)
    exact (hq.left.under.under.someMem (P := fun z k => z.2.2 = k)
      (contextReads.left.right.right.natEq contextReads.right)).congr fun _ => by simp

private theorem Reads.wellFormed {i : X → Input} (hi : Reads i) :
    Tests (fun x => WellFormed (i x)) := by
  unfold WellFormed
  refine Tests.both (hi.right.left.every ?_) ((hi.query hi.right.right.right.right.left).both
    (hi.query hi.right.right.right.right.right))
  refine contextReads.right.right.every (Tests.both
    (contextReads.right.count contextReads.left.right.left) (contextReads.right.every ?_))
  exact contextReads.right.lt hi.left.under.under.under

private theorem Reads.valid {i : X → Input} {t : X → Table} (hi : Reads i) (ht : Reads t) :
    Tests (fun x => Valid (i x) (t x)) := by
  unfold Valid
  refine ht.every (Tests.both (hi.under.term contextReads.right.right) (ht.under.every ?_))
  exact (contextReads.left.right.left.termEq contextReads.right.left).implies
    (contextReads.left.right.right.termEq contextReads.right.right)

private theorem Reads.sends {t : X → Table} {a b : X → Atom} (ht : Reads t) (ha : Reads a)
    (hb : Reads b) : Tests (fun x => Sends (t x) (a x) (b x)) := by
  unfold Sends
  refine Tests.both (ha.left.natEq hb.left) (ha.right.along hb.right ?_)
  refine Tests.both ((contextReads.right.left.left.tag 2).either
    (contextReads.right.left.termEq contextReads.right.right)) ?_
  refine (ht.under.someMem (P := fun z p => z.2.1 = p.1 ∧ z.2.2 = p.2)
    ((contextReads.left.right.left.termEq contextReads.right.left).both
      (contextReads.left.right.right.termEq contextReads.right.right))).congr ?_
  intro z
  simp only [← Prod.ext_iff, Prod.mk.eta]
  simp

end Tests

private theorem testAcceptance : Tests (fun z : Input × Table => Accepts z.1 z.2) := by
  have hi := (contextReads (X := Input × Table)).left
  have ht := (contextReads (X := Input × Table)).right
  have ha := hi.right.right.right.right.left
  have hb := hi.right.right.right.right.right
  unfold Accepts
  refine hi.wellFormed.both ((hi.valid ht).both (Tests.both ?_
    (Tests.both (ha.right.every (hb.right.under.someMem ?_))
      (hb.right.every (ha.right.under.someMem ?_)))))
  · rw [← List.forall₂_eq_eq_eq (α := ℕ)]
    exact ha.left.along hb.left (contextReads.right.left.natEq contextReads.right.right)
  · exact ht.under.under.sends contextReads.left.right contextReads.right
  · exact ht.under.under.sends contextReads.right contextReads.left.right

/-! ## Verifying the pair of raw bit strings -/

private theorem verifier_exists :
    ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w, v (x, w) = true ↔
      ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ Accepts i t := by
  obtain ⟨test, ht, et⟩ := testAcceptance
  have dec : PolyDecodable (Input × Table) := by
    unfold Input Table ConjunctiveQueryFoldabilityInstance ConjunctiveQuery Term
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  let run (s : Bits) := (bitDecode (α := Input × Table) s).isSome && test s
  have hrun : IsPolyTime run := combine Bool.and (dec id ⟨Turing.idComputableInPolyTime _⟩) ht
  refine ⟨fun q => run (delimit q.1 ++ q.2), ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hpack := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (hpack.comp hrun) fun ⟨x, w⟩ => ?_
    change run (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · have pair : bitDecode (α := Input × Table) (delimit x ++ w) =
        (bitDecode x).bind fun i => (bitDecode w).map fun t => (i, t) := by
      rw [bitDecode_prod_eq, undelimit_delimit]
      rfl
    cases hx : bitDecode (α := Input) x with
    | none => simp [run, pair, hx]
    | some i =>
      cases hw : bitDecode (α := Table) w with
      | none => simp [run, pair, hx, hw]
      | some t =>
        have e := et (delimit x ++ w) (i, t) (by rw [pair, hx, hw]; rfl)
        simp [run, pair, hx, hw, e]

/-- **CONJUNCTIVE QUERY FOLDABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem conjunctiveQueryFoldability_mem_NP :
    conjunctiveQueryFoldabilityDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, ev⟩ := verifier_exists
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 39), v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [conjunctiveQueryFoldabilityDec, hx, ev]
  | some i =>
    simp only [conjunctiveQueryFoldabilityDec, hx, decide_eq_true_eq, ev]
    constructor
    · rintro ⟨hw, σ, hσ, hd, he⟩
      refine ⟨bitEncode (traceTable i σ), ?_, i, traceTable i σ, rfl, bitDecode_bitEncode _,
        trace_complete hw hσ hd he⟩
      simpa using trace_bound hx hw hσ
    · rintro ⟨_, _, j, t, hj, _, ha⟩
      obtain rfl := Option.some.inj hj
      exact ha.sound

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
