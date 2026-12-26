/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Verifier
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Tactic.Ring

/-!
# Polynomial verification of the planar kernel certificate

Bounded quantifiers become list scans. Pairwise and orientation
comparisons need only natural-number arithmetic. The verifier decodes
both inputs, using a loop when the instance fails to decode and an
empty certificate when the witness fails to decode. For every yes-instance
there is a certificate whose row count and row lengths are polynomially
bounded in the size of the canonical input encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding ComplexityTheory

section Tests

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- Filtering a polynomially computed list by a polynomial Boolean
test with access to the input is polynomial on canonical encodings,
by `PolyRaw.listFlatMap` with singleton or empty output. -/
theorem raw_filter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun x : α × β => f x.1 x.2)) : PolyRaw fun x => (l x).filter (f x) := by
  refine (PolyRaw.listFlatMap (f := fun x y => if f x y then [y] else []) hl
    (hf.ite PolyRaw.snd.singleton PolyRaw.nil)).congr ?_
  intro x
  induction l x with
  | nil => rfl
  | cons b l ih => cases e : f x b <;> simp [e, ih]

/-- The truth value of a predicate is polynomial-time computable on
the canonical encodings of its inputs. -/
def Test (p : α → Prop) : Prop := PolyRaw fun x => @decide (p x) (Classical.propDecidable _)

namespace Test

variable {P Q : α → Prop} {l : α → List β} {f g : α → ℕ}

/-- Pointwise equivalent predicates inherit a polynomial test via `PolyRaw.congr`. -/
theorem congr (h : Test P) (e : ∀ a, P a ↔ Q a) : Test Q := by
  unfold Test at *
  exact h.congr fun a => Bool.eq_iff_iff.mpr (by simp [e a])

/-- Pull a polynomial test back along a polynomial map on canonical
encodings by `PolyRaw.comp`. -/
theorem pre {f : β → α} (h : Test P) (hf : PolyRaw f) : Test fun x => P (f x) :=
  hf.comp h

/-- Conjunction preserves polynomial testability by `PolyRaw.boolOp`. -/
theorem conj (h : Test P) (k : Test Q) : Test fun x => P x ∧ Q x := by
  refine (PolyRaw.boolOp (· && ·) h k).congr fun a => Bool.eq_iff_iff.mpr ?_
  simp

/-- Disjunction preserves polynomial testability by `PolyRaw.boolOp`. -/
theorem disj (h : Test P) (k : Test Q) : Test fun x => P x ∨ Q x := by
  refine (PolyRaw.boolOp (· || ·) h k).congr fun a => Bool.eq_iff_iff.mpr ?_
  simp

/-- Negation preserves polynomial testability by `PolyRaw.boolOp`. -/
theorem neg (h : Test P) : Test fun x => ¬ P x := by
  refine (PolyRaw.boolOp (fun a _ => !a) h h).congr fun a => Bool.eq_iff_iff.mpr ?_
  simp

/-- Implication between polynomially testable predicates is polynomially testable. -/
theorem imp (h : Test P) (k : Test Q) : Test fun x => P x → Q x :=
  (h.neg.disj k).congr fun _ => or_iff_not_imp_left.trans (by simp)

/-- Equivalence between polynomially testable predicates is polynomially testable. -/
theorem iff (h : Test P) (k : Test Q) : Test fun x => P x ↔ Q x :=
  ((h.imp k).conj (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

/-- A polynomial Boolean function gives a polynomial test for being true. -/
theorem truth {f : α → Bool} (h : PolyRaw f) : Test fun x => f x = true :=
  h.congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Strict order of two polynomially computed natural numbers has a
polynomial test via `PolyRaw.natLt`. -/
theorem lt (h : PolyRaw f) (k : PolyRaw g) : Test fun x => f x < g x :=
  (truth ((h.pair k).comp PolyRaw.natLt)).congr fun _ => by simp

/-- Weak order of two polynomially computed natural numbers has a polynomial test. -/
theorem le (h : PolyRaw f) (k : PolyRaw g) : Test fun x => f x ≤ g x :=
  (lt k h).neg.congr fun _ => by simp

/-- Equality of two polynomially computed natural numbers has a
polynomial test via `PolyRaw.natEq`. -/
theorem eq (h : PolyRaw f) (k : PolyRaw g) : Test fun x => f x = g x :=
  (truth ((h.pair k).comp PolyRaw.natEq)).congr fun _ => by simp

/-- Disequality of two polynomially computed natural numbers has a polynomial test. -/
theorem ne (h : PolyRaw f) (k : PolyRaw g) : Test fun x => f x ≠ g x := (eq h k).neg

/-- A polynomial test computes the Boolean decision for any decidability witness. -/
theorem raw (h : Test P) (D : ∀ a, Decidable (P a)) :
    PolyRaw (fun x => @decide (P x) (D x)) := by
  unfold Test at h
  exact h.congr fun _ => Bool.eq_iff_iff.mpr (by simp)

/-- Universal quantification over a polynomially computed list preserves polynomial
testability when the element test on input and element is polynomial. -/
theorem all {R : α → β → Prop} (hl : PolyRaw l) (hr : Test fun x : α × β => R x.1 x.2) :
    Test fun x => ∀ y ∈ l x, R x y := by
  classical
  have hd := raw_filter (f := fun x y => decide (¬ R x y)) hl (hr.neg.raw fun _ => inferInstance)
  refine (eq (hd.comp PolyRaw.length) (PolyRaw.const 0)).congr fun x => ?_
  simp [List.filter_eq_nil_iff]

/-- Existential quantification over a polynomially computed list preserves polynomial
testability when the element test on input and element is polynomial. -/
theorem some {R : α → β → Prop} (hl : PolyRaw l) (hr : Test fun x : α × β => R x.1 x.2) :
    Test fun x => ∃ y ∈ l x, R x y := by
  refine (all (R := fun x y => ¬ R x y) hl hr.neg).neg.congr ?_
  simp

end Test

end Tests

section Checker

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem first_raw {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).1 :=
  h.comp PolyRaw.fst

private theorem second_raw {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).2 :=
  h.comp PolyRaw.snd

private theorem member {l : α → List β} {g : α → β}
    (hl : PolyRaw l) (hg : PolyRaw g)
    (e : Test fun x : β × β => x.1 = x.2) : Test fun x => g x ∈ l x := by
  have eq := e.pre ((PolyRaw.fst.comp hg).pair (PolyRaw.snd (α := α) (β := β)))
  exact (Test.some (R := fun x b => g x = b) hl eq).congr fun _ => by simp

private theorem nodup {l : α → List β} [BEq β] [LawfulBEq β]
    (hl : PolyRaw l) (e : Test fun x : β × β => x.1 = x.2) :
    Test fun x => (l x).Nodup := by
  have h : Test fun y : α × β => (l y.1).count y.2 ≤ 1 := by
    have k := e.pre (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd) :
      PolyRaw (fun z : (α × β) × β => (z.2, z.1.2)))
    have t : PolyRaw (fun z : (α × β) × β => z.2 == z.1.2) := by
      unfold Test at k
      exact k.congr fun _ => Bool.eq_iff_iff.mpr (by simp)
    have m := raw_filter (f := fun y b => b == y.2) (PolyRaw.fst.comp hl) t
    simp only [List.count_eq_length_filter]
    exact Test.le (m.comp PolyRaw.length) (PolyRaw.const _)
  refine (Test.all (R := fun x b => (l x).count b ≤ 1) hl h).congr fun x => ?_
  rw [List.nodup_iff_count_le_one]
  exact ⟨fun hn a => by
    by_cases ha : a ∈ l x
    · exact hn a ha
    simp [List.count_eq_zero_of_not_mem ha], fun hn a _ => hn a⟩

private theorem eq_pair : Test fun p : Arc × Arc => p.1 = p.2 := by
  exact ((Test.eq (first_raw PolyRaw.fst) (first_raw PolyRaw.snd)).conj
    (Test.eq (second_raw PolyRaw.fst) (second_raw PolyRaw.snd))).congr
    fun _ => Prod.ext_iff.symm

private theorem poly_labels {l : α → List Arc} (h : PolyRaw l) :
    PolyRaw fun x => labels (l x) :=
  h.listFlatMap (f := fun _ (e : Arc) => [e.1, e.2])
    ((first_raw PolyRaw.snd).cons (second_raw PolyRaw.snd).singleton)

private theorem poly_caps {l : α → List Arc} {x : α → ℕ} (h : PolyRaw l) (hx : PolyRaw x) :
    Test fun a => Caps (l a) (x a) := by
  have aux (f : Arc → ℕ) (hf : PolyRaw f) : PolyRaw fun a =>
      ((l a).filter (fun i => f i == x a)).length := by
    have e := (PolyRaw.snd.comp hf).pair (PolyRaw.fst.comp hx)
    exact (raw_filter h (f := fun a i => f i == x a) ((e.comp PolyRaw.natEq).congr
      (fun _ => Bool.eq_iff_iff.mpr (by simp)))).comp PolyRaw.length
  have he := aux Prod.snd PolyRaw.snd
  have hl := aux Prod.fst PolyRaw.fst
  exact (Test.le (he.natAdd hl) (PolyRaw.const 3)).conj
    ((Test.le he (PolyRaw.const 2)).conj (Test.le hl (PolyRaw.const 2)))

private theorem poly_input : Test Kernel.WellFormed := by
  unfold Kernel.WellFormed
  apply Test.conj
  · exact nodup PolyRaw.snd eq_pair
  apply Test.all PolyRaw.snd
  exact (Test.lt (first_raw PolyRaw.snd) (first_raw PolyRaw.fst)).conj
    ((Test.lt (second_raw PolyRaw.snd) (first_raw PolyRaw.fst)).conj
      (Test.ne (first_raw PolyRaw.snd) (second_raw PolyRaw.snd)))

variable {l : α → List Arc} {a b c d : α → Row}

private theorem poly_left (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) :
    Test fun x => LeftTurn (a x) (b x) (c x) := by
  unfold LeftTurn
  apply Test.lt
  all_goals
    repeat' first | apply PolyRaw.natAdd | apply PolyRaw.natMul | assumption |
      apply first_raw | apply second_raw

private theorem poly_side (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c)
    (hd : PolyRaw d) : Test fun x => SameSide (a x) (b x) (c x) (d x) :=
  ((poly_left ha hb hc).conj (poly_left ha hb hd)).disj
    ((poly_left hb ha hc).conj (poly_left hb ha hd))

private theorem arc_mem {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (hl : PolyRaw l) :
    Test fun x => (i x, j x) ∈ l x := member hl (hi.pair hj) eq_pair

private theorem linked {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (hl : PolyRaw l) :
    Test fun x => Linked (l x) (i x) (j x) :=
  (arc_mem hi hj hl).disj (arc_mem hj hi hl)

private theorem poly_position : Test Position := by
  unfold Position
  apply Test.conj
  · apply Test.all PolyRaw.id
    apply Test.all PolyRaw.fst
    have i : PolyRaw (fun x : (Certificate × Row) × Row => x.1.2) := second_raw PolyRaw.fst
    have j : PolyRaw (fun x : (Certificate × Row) × Row => x.2) := PolyRaw.snd
    exact (Test.ne (first_raw i) (first_raw j)).imp
      ((Test.ne (first_raw (second_raw i)) (first_raw (second_raw j))).disj
        (Test.ne (first_raw (second_raw (second_raw i))) (first_raw (second_raw (second_raw j)))))
  apply Test.all PolyRaw.id
  apply Test.all PolyRaw.fst
  apply Test.all (first_raw PolyRaw.fst)
  have i : PolyRaw (fun x : ((Certificate × Row) × Row) × Row => x.1.1.2) :=
    second_raw (first_raw PolyRaw.fst)
  have j : PolyRaw (fun x : ((Certificate × Row) × Row) × Row => x.1.2) := second_raw PolyRaw.fst
  have k : PolyRaw (fun x : ((Certificate × Row) × Row) × Row => x.2) := PolyRaw.snd
  exact (Test.ne (first_raw i) (first_raw j)).imp
    ((Test.ne (first_raw i) (first_raw k)).imp ((Test.ne (first_raw j) (first_raw k)).imp
      ((poly_left i j k).disj (poly_left i k j))))
private theorem apart_four (hl : PolyRaw l) (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) (hd : PolyRaw d) :
    Test fun x => (a x).1 ≠ (b x).1 → (c x).1 ≠ (d x).1 →
      Linked (l x) (a x).1 (b x).1 → Linked (l x) (c x).1 (d x).1 →
      (a x).1 ≠ (c x).1 → (a x).1 ≠ (d x).1 → (b x).1 ≠ (c x).1 → (b x).1 ≠ (d x).1 →
      SameSide (a x) (b x) (c x) (d x) ∨ SameSide (c x) (d x) (a x) (b x) :=
  (Test.ne (first_raw ha) (first_raw hb)).imp ((Test.ne (first_raw hc) (first_raw hd)).imp
    ((linked (first_raw ha) (first_raw hb) hl).imp ((linked (first_raw hc) (first_raw hd) hl).imp
    ((Test.ne (first_raw ha) (first_raw hc)).imp ((Test.ne (first_raw ha) (first_raw hd)).imp
    ((Test.ne (first_raw hb) (first_raw hc)).imp ((Test.ne (first_raw hb) (first_raw hd)).imp
    ((poly_side ha hb hc hd).disj (poly_side hc hd ha hb)))))))))

private theorem poly_apart : Test fun x : List Arc × Certificate => Apart x.1 x.2 := by
  unfold Apart
  apply Test.all PolyRaw.snd
  apply Test.all (second_raw PolyRaw.fst)
  apply Test.all (second_raw (first_raw PolyRaw.fst))
  apply Test.all (second_raw (first_raw (first_raw PolyRaw.fst)))
  apply apart_four
  all_goals repeat' first | apply first_raw | apply second_raw | exact PolyRaw.id

private theorem poly_equations : Test fun x : List Arc × Certificate => Equations x.1 x.2 := by
  unfold Equations
  repeat' first | apply Test.all | apply Test.iff | apply Test.truth | apply Test.neg |
    apply Test.some | apply Test.conj | apply arc_mem | apply first_raw |
    apply second_raw | exact PolyRaw.id

private theorem poly_cover : Test fun x : List Arc × Certificate => Covers x.1 x.2 := by
  unfold Covers
  refine Test.conj ?_ (Test.conj ?_ ?_)
  · apply nodup _ (Test.eq PolyRaw.fst PolyRaw.snd)
    exact PolyRaw.snd.listMap (f := fun _ (a : Row) => a.1) (first_raw PolyRaw.snd)
  · apply Test.all PolyRaw.snd
    exact member (poly_labels (first_raw PolyRaw.fst)) (first_raw PolyRaw.snd)
      (Test.eq PolyRaw.fst PolyRaw.snd)
  apply Test.all (poly_labels PolyRaw.fst)
  apply Test.some (second_raw PolyRaw.fst)
  exact Test.eq (first_raw PolyRaw.snd) (second_raw PolyRaw.fst)

/-- The full typed certificate predicate is polynomial on the canonical
encodings of the instance and list of records. -/
theorem poly_accepts : Test fun x : KernelInstance × Certificate => Accepts x.1 x.2 := by
  have hl := second_raw (PolyRaw.fst (α := KernelInstance) (β := Certificate))
  have hw := hl.pair PolyRaw.snd
  unfold Accepts
  refine (poly_input.pre PolyRaw.fst).conj (Test.conj ?_ ((poly_cover.pre hw).conj
    ((poly_equations.pre hw).conj ((poly_position.pre PolyRaw.snd).conj (poly_apart.pre hw)))))
  apply Test.all (poly_labels hl)
  exact poly_caps (PolyRaw.fst.comp hl) PolyRaw.snd

end Checker

private theorem canon : PolyCanonical KernelInstance :=
  polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))

private def input (x : List Bool) : KernelInstance :=
  (bitDecode x).elim (1, [(0, 0)]) id

private def records (w : List Bool) : Certificate :=
  (bitDecode w).elim [] id

private noncomputable def verifier (p : List Bool × List Bool) : Bool :=
  @decide (Accepts (input p.1) (records p.2)) (Classical.propDecidable _)

private theorem poly_verifier : IsPolyTime verifier := by
  have h : PolyRaw input :=
    PolyRaw.of_bits (PolyRaw.decodeElim canon
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
      (show PolyRaw (fun a : KernelInstance => a) from PolyRaw.id) (1, [(0, 0)]))
  have k : PolyRaw records :=
    PolyRaw.of_bits (PolyRaw.decodeElim
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
          FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool))))
      (show PolyRaw (fun a : Certificate => a) from PolyRaw.id) [])
  exact (((PolyRaw.fst.comp h).pair (PolyRaw.snd.comp k)).comp poly_accepts).isPolyTime

private theorem list_bound (w : Certificate) (m : ℕ)
    (h : ∀ a ∈ w, (bitEncode a).length ≤ m) :
    (bitEncode w).length ≤ w.length * (2*m + 1) := by
  induction w with
  | nil => simp [PolyRaw.encode_nil]
  | cons a w ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    have he := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have ha := h a List.mem_cons_self
    omega

open SimpleGraph.PlanarGrid

private theorem size_bound {i : KernelInstance} (h : WellFormed i) (k : KernelFeasible i)
    (m : ℕ) (hm : (bitEncode i).length ≤ m) :
    ∃ w, Accepts i w ∧ (bitEncode w).length ≤
      2*m * (2*(2*m + 4 * bitBound (2*m) + 4) + 1) := by
  obtain ⟨w, hw, hl, he⟩ := certificate_of_kernel h k
  have hu := PolyRaw.length_le_encode_list i.2
  rw [PolyRaw.encode_prod, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode] at hm
  have hb : Fintype.card (Active i.2) ≤ 2*m := (card_active i.2).trans (by omega)
  have hb' : bitBound (Fintype.card (Active i.2)) ≤ bitBound (2*m) := by
    unfold bitBound
    gcongr
  refine ⟨w, hw, (list_bound w (2*m + 4 * bitBound (2*m) + 4) ?_).trans
    (Nat.mul_le_mul_right _ (by omega))⟩
  intro a ha
  obtain ⟨hn, hx, hy⟩ := he a ha
  have h₁ := Nat.size_le_size hn.le
  rw [PolyRaw.encode_prod, PolyRaw.encode_prod a.2, PolyRaw.encode_prod a.2.2]
  simp only [List.length_append, length_delimit, PolyRaw.encode_bool, List.length_cons,
    List.length_nil, BinaryNatEncoding.length_bitEncode]
  omega

open Polynomial

/-- The language of well-formed planar digraphs satisfying the three
degree bounds and admitting a kernel belongs to NP. -/
theorem mem_np : planarKernelDegreeBoundedDec ∈ NP := by
  classical
  obtain ⟨f, hf, he⟩ := canon
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hf
  let n : Polynomial ℕ := 2*p
  let b : Polynomial ℕ := 6*(n+3)^2 + 2
  refine ⟨n * (2*(n + 4*b + 4) + 1), verifier, poly_verifier, fun x => ?_⟩
  have hv (w) : verifier (x,w) = true ↔ Accepts (input x) (records w) := by
    unfold verifier; exact decide_eq_true_iff
  simp only [hv, input, planarKernelDegreeBoundedDec]
  cases h : bitDecode (α := KernelInstance) x with
  | none =>
    simp [Accepts, Kernel.WellFormed]
  | some i =>
    simp only [Option.elim_some, id_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hk⟩
      obtain ⟨w, hw, hs⟩ := size_bound hi hk (p.eval x.length) (by rw [← he x i h]; exact hp x)
      refine ⟨bitEncode w, ?_, ?_⟩
      · simpa [n, b, bitBound] using hs
      simpa [records, bitDecode_bitEncode] using hw
    rintro ⟨w, _, ha⟩
    exact ha.sound

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
