/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# CONSISTENT 2-TERM DNF belongs to NP

An instance gives the number `n` of variables and the positive and negative examples. A
certificate is a DNF formula `φ`, a list of terms, each a list of literals `(v, b)`. The check
`check i φ` asks that `φ` has at most two terms, that each literal names a variable below `n`,
that every example has length `n`, and that `φ` is true on every positive example and false on
every negative example.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  consistent formula, and a well-formed instance with a consistent formula passes a short
  certificate: the empty formula when there is no positive example, and otherwise the same
  formula with the literals of each term listed once, in the order of their variables. The
  certificate has at most `40 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le_of_decode`).
* `checkPoly`: nested list tests read each literal's variable in the example with default `false`.
* `consistentTwoTermDNF_mem_NP`: CONSISTENT 2-TERM DNF belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests (mem_NP_of_checks)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-! ### The check on decoded instances -/

/-- The certificate: a DNF formula, a list of terms, each a list of literals `(v, b)`. -/
private abbrev Certificate := List (List (ℕ × Bool))

/-- A literal `(v, b)` holds on an example `x` when entry `v` of `x` is `b`, a missing entry
reading as `false`. -/
private def litHolds (x : List Bool) (l : ℕ × Bool) : Bool :=
  x.getD l.1 false == l.2

/-- All literals of a term hold on an example. -/
private def termHolds (x : List Bool) (t : List (ℕ × Bool)) : Bool :=
  t.all (litHolds x)

/-- Some term of a formula holds on an example. -/
private def sat (x : List Bool) (φ : Certificate) : Bool :=
  φ.any (termHolds x)

private theorem sat_iff (x : List Bool) (φ : Certificate) :
    sat x φ = true ↔ dnfSat (assignment x) φ := by
  simp [sat, termHolds, litHolds, dnfSat, assignment]

/-- The check of a certificate against a decoded instance. -/
private def check (i : ConsistentTwoTermDNFInstance) (φ : Certificate) : Bool :=
  !decide (2 < φ.length) && φ.all (fun t => t.all fun l => decide (l.1 < i.1)) &&
    i.2.1.all (fun x => decide (x.length = i.1)) &&
    i.2.2.all (fun x => decide (x.length = i.1)) &&
    i.2.1.all (fun x => sat x φ) && i.2.2.all (fun x => !sat x φ)

/-- **Soundness.** A passing certificate gives a well-formed instance with a consistent
formula. -/
private theorem check_sound {i : ConsistentTwoTermDNFInstance} {φ : Certificate}
    (h : check i φ = true) : WellFormed i ∧ ConsistentTwoTermDNFFeasible i := by
  obtain ⟨n, pos, neg⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlen, hlit⟩, hpl⟩, hnl⟩, hpos⟩, hneg⟩ := h
  refine ⟨fun x hx => ?_, φ, by omega, hlit, fun x hx => (sat_iff x φ).1 (hpos x hx),
    fun x hx hs => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hpl x hx
    · exact hnl x hx
  · have h₁ := hneg x hx
    rw [(sat_iff x φ).2 hs] at h₁
    exact Bool.false_ne_true h₁.symm

/-- The literals of a term that name a variable below `n`, each listed once, in the order of
their variables: at most two per variable. -/
private def canon (n : ℕ) (t : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (List.range n).flatMap fun v => ([(v, true), (v, false)] : List (ℕ × Bool)).filter (· ∈ t)

private theorem mem_canon {n : ℕ} {t : List (ℕ × Bool)} {l : ℕ × Bool} :
    l ∈ canon n t ↔ l ∈ t ∧ l.1 < n := by
  obtain ⟨v, b⟩ := l
  simp only [canon, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht⟩ <;> exact ⟨ht, hw⟩
  · rintro ⟨ht, hv⟩
    cases b
    · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩, ht⟩
    · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩, ht⟩

private theorem length_canon_le (n : ℕ) (t : List (ℕ × Bool)) : (canon n t).length ≤ 2 * n := by
  induction n with
  | zero => simp [canon]
  | succ n ih =>
    have h₂ := List.length_filter_le (· ∈ t) ([(n, true), (n, false)] : List (ℕ × Bool))
    simp only [canon, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih h₂ ⊢
    simp only [List.length_cons, List.length_nil] at h₂
    omega

private theorem termHolds_canon {n : ℕ} {t : List (ℕ × Bool)} (ht : ∀ l ∈ t, l.1 < n)
    (x : List Bool) : termHolds x (canon n t) = termHolds x t := by
  rw [Bool.eq_iff_iff]
  simp only [termHolds, List.all_eq_true, mem_canon]
  exact ⟨fun h l hl => h l ⟨hl, ht l hl⟩, fun h l hl => h l hl.1⟩

private theorem sat_canon {n : ℕ} {φ : Certificate} (hφ : ∀ t ∈ φ, ∀ l ∈ t, l.1 < n)
    (x : List Bool) : sat x (φ.map (canon n)) = sat x φ := by
  rw [Bool.eq_iff_iff]
  simp only [sat, List.any_map, List.any_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rwa [termHolds_canon (hφ t ht)] at h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rwa [termHolds_canon (hφ t ht)]⟩

/-- The certificate of a consistent formula: the empty formula when there is no positive
example, and otherwise the same formula with the literals of each term listed once, in the order
of their variables. -/
private def certificateOf (i : ConsistentTwoTermDNFInstance) (φ : Certificate) : Certificate :=
  if i.2.1.isEmpty then [] else φ.map (canon i.1)

/-- **Completeness.** A well-formed instance with a consistent formula passes the certificate of
that formula. -/
private theorem check_complete {i : ConsistentTwoTermDNFInstance} (hw : WellFormed i)
    {φ : Certificate} (hφ₁ : φ.length ≤ 2) (hφ₂ : ∀ t ∈ φ, ∀ l ∈ t, l.1 < i.1)
    (hpos : ∀ x ∈ i.2.1, dnfSat (assignment x) φ) (hneg : ∀ x ∈ i.2.2, ¬ dnfSat (assignment x) φ) :
    check i (certificateOf i φ) = true := by
  obtain ⟨n, pos, neg⟩ := i
  dsimp only at hφ₂ hpos hneg
  have hpl : ∀ x ∈ pos, x.length = n := fun x hx => hw x (List.mem_append_left _ hx)
  have hnl : ∀ x ∈ neg, x.length = n := fun x hx => hw x (List.mem_append_right _ hx)
  simp only [check, certificateOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true]
  by_cases hp : pos.isEmpty
  · have hp' : pos = [] := List.isEmpty_iff.1 hp
    subst hp'
    simp only [hp, ite_true, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨⟨by omega, hnl⟩, fun x _ => ?_⟩
    simp [sat]
  · simp only [hp, Bool.false_eq_true, ite_false, List.length_map]
    refine ⟨⟨⟨⟨⟨by omega, ?_⟩, hpl⟩, hnl⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
    · intro t' ht' l hl
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht'
      exact (mem_canon.1 hl).2
    · rw [sat_canon hφ₂, sat_iff]
      exact hpos x hx
    · rw [sat_canon hφ₂]
      cases h : sat x φ
      · rfl
      · exact absurd ((sat_iff x φ).1 h) (hneg x hx)

/-! ### Polynomial-time tests on decoded inputs -/

private theorem checksSat {α : Type} [BitstringEncoding α] {x : α → List Bool}
    {φ : α → Certificate} (hx : Decoded.Reads x) (hφ : Decoded.Reads φ) :
    Decoded.Tests (fun a => sat (x a) (φ a) = true) := by
  simp only [sat, termHolds, List.any_eq_true, List.all_eq_true]
  apply hφ.ex
  apply Decoded.source.right.all
  have h := Decoded.source (α := (α × List (ℕ × Bool)) × (ℕ × Bool))
  obtain ⟨_, hv, ev⟩ := hx.up.up.getD h.right.left false
  obtain ⟨_, hb, eb⟩ := h.right.right
  refine ⟨_, combine (· == ·) (polyHead hv) (polyHead hb), fun s z hz => ?_⟩
  rw [bool_eq_of_decode (ev s z hz), bool_eq_of_decode (eb s z hz)]
  rfl

private theorem checkPoly :
    Decoded.Tests (fun z : ConsistentTwoTermDNFInstance × Certificate => check z.1 z.2 = true) := by
  have h := Decoded.source (α := ConsistentTwoTermDNFInstance × Certificate)
  have hn := h.left.left
  have hp := h.left.right.left
  have hm := h.left.right.right
  have hφ := h.right
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]
  apply Decoded.Tests.both ((Decoded.fixed 2).ltLen hφ).neg
  apply Decoded.Tests.both
  · apply hφ.all
    apply Decoded.source.right.all
    exact Decoded.source.right.left.lt hn.up.up
  apply Decoded.Tests.both (hp.all (Decoded.source.right.lenEq hn.up))
  apply Decoded.Tests.both (hm.all (Decoded.source.right.lenEq hn.up))
  apply Decoded.Tests.both (hp.all (checksSat Decoded.source.right hφ.up))
  exact hm.all (checksSat Decoded.source.right hφ.up).neg

/-! ### The certificate is short -/

-- A literal that names a variable below `n` has an encoding of at most `2 n + 2` bits.
private theorem length_bitEncode_lit_le {n : ℕ} {l : ℕ × Bool} (hl : l.1 < n) :
    (bitEncode l).length ≤ 2 * n + 2 := by
  rw [length_bitEncode_prod, show (bitEncode l.1).length = l.1.size from
    BinaryNatEncoding.length_encodeNat _, show (bitEncode l.2).length = 1 from rfl]
  have := size_le_self l.1
  omega

/-- **The certificate is short.** For a well-formed instance and a formula with at most two
terms, the certificate is at most `40 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConsistentTwoTermDNFInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {φ : Certificate} (hφ : φ.length ≤ 2) :
    (bitEncode (certificateOf i φ)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, pos, neg⟩ := i
  unfold certificateOf
  dsimp only
  by_cases hp : pos.isEmpty
  · simp only [hp, ite_true]
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  · simp only [hp, Bool.false_eq_true, ite_false]
    -- Some positive example has length `n`, and it is part of the input.
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil pos (by simpa using hp)
    have hyn : y.length = n := hw y (List.mem_append_left _ hy)
    obtain ⟨Np, r, hxe, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    obtain ⟨Pp, Ngp, hre, hPp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
    have hsum := sum_le_of_decode (α := List Bool) List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hPp
    have hy' : y.length ≤ (pos.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hy)
    have hn : n ≤ x.length := by
      rw [hxe, hre]
      simp only [List.length_append, length_delimit]
      omega
    -- Each term lists at most `2 n` literals, each with an encoding of at most `2 n + 2` bits.
    have hterm : ∀ t ∈ φ.map (canon n), (bitEncode t).length ≤ 2 * n * (2 * (2 * n + 2) + 1) := by
      intro t' ht'
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht'
      refine (length_bitEncode_list_le fun l hl => length_bitEncode_lit_le
        (mem_canon.1 hl).2).trans ?_
      exact Nat.mul_le_mul_right _ (length_canon_le n t)
    have hφ' := length_bitEncode_list_le hterm
    rw [List.length_map] at hφ'
    have h₁ : φ.length * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) ≤
        2 * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) := Nat.mul_le_mul_right _ hφ
    have h₂ : 2 * (2 * (2 * n * (2 * (2 * n + 2) + 1)) + 1) ≤ 40 * (x.length + 1) ^ 2 := by
      nlinarith
    exact hφ'.trans (h₁.trans h₂)

/-- **CONSISTENT 2-TERM DNF belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem consistentTwoTermDNF_mem_NP :
    consistentTwoTermDNFDec ∈ Cslib.Complexity.NP := by
  classical
  have hexamples := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hi : PolyDecodable ConsistentTwoTermDNFInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hexamples hexamples)
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ConsistentTwoTermDNFFeasible i)
    (check := fun i φ => check i φ = true) hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := ConsistentTwoTermDNFInstance) x <;>
      simp [consistentTwoTermDNFDec, hx]
  · obtain ⟨hw, φ, hφ₁, hφ₂, hpos, hneg⟩ := h
    exact ⟨certificateOf i φ, check_complete hw hφ₁ hφ₂ hpos hneg,
      by simpa using length_certificateOf_le_of_decode hx hw hφ₁⟩

end MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
