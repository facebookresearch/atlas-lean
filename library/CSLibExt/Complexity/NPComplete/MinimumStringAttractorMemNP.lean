/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Infix

/-!
# MINIMUM STRING ATTRACTOR belongs to NP

Besides the marked positions, a certificate gives a dictionary of substrings. The verifier checks
that it contains the input word and is closed under deleting a letter at either end. Thus every
substring is listed. For each nonempty entry, the verifier looks for a factorization of the input
into a prefix, that entry and a suffix, with a mark in the middle factor. Prefixes and suffixes
can themselves be sought in the dictionary. This uses only loops over framed lists and comparisons
of decoded natural numbers, even for noncanonical encodings of letters and positions.

Source:
D. Kempa and N. Prezza, "At the roots of dictionary compression: string attractors",
Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 827-840,
doi:10.1145/3188745.3188814; full version arXiv:1710.10964, Definition 3.1 (string attractor),
Section 4 (the language `ATTRACTOR`) and Theorem 4.2 (with `k = n`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- An instance: the string `T` (letters are natural numbers) and the size bound `p`. -/
abbrev MinimumStringAttractorInstance := List ℕ × ℕ

/-- The substring `T[i..j]` of `T` (0-based, both ends included); it has length `j + 1 - i`
when `i ≤ j < |T|`. -/
def substring (T : List ℕ) (i j : ℕ) : List ℕ :=
  (T.drop i).take (j + 1 - i)

/-- `Γ` is a string attractor of `T` (Kempa and Prezza, Definition 3.1): a set of positions of
`T` such that every substring `T[i..j]` with `i ≤ j < |T|` has an occurrence
`T[i'..j'] = T[i..j]` with `i' ≤ j' < |T|` and some position of `Γ` in `[i', j']`; pairs with
`j ≥ |T|` are not tested. -/
def IsStringAttractor (T : List ℕ) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧ substring T i' j' = substring T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- `T` has a string attractor of size at most `p`. -/
def MinimumStringAttractorFeasible (i : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsStringAttractor i.1 Γ ∧ Γ.card ≤ i.2

open Classical in
/-- MINIMUM STRING ATTRACTOR as a decision problem over bitstrings. -/
noncomputable def minimumStringAttractorDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumStringAttractorInstance) x with
  | some i => decide (MinimumStringAttractorFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)
open DecodedInputTests

/-! ### Dictionary certificates -/

private abbrev Certificate := List ℕ × List (List ℕ)

/-- A mark lies in the copy of `u` immediately following `a`. -/
private def marked (L a u : List ℕ) : Bool :=
  L.any fun x => !decide (x < a.length) && decide (x < (a ++ u).length)

private def covered (T L : List ℕ) (D : List (List ℕ)) (u : List ℕ) : Bool :=
  D.any fun a => marked L a u && D.any fun b => decide (T = a ++ u ++ b)

/-- The two deletions need not have the same result or delete the same letter. -/
private def row (T L : List ℕ) (D : List (List ℕ)) (u : List ℕ) : Bool :=
  u.isEmpty ||
    ((D.any fun v => u.any fun x => decide (u = x :: v)) &&
      (D.any fun v => u.any fun x => decide (u = v ++ [x])) && covered T L D u)

private def check (T : List ℕ) (p : ℕ) (L : List ℕ) (D : List (List ℕ)) : Bool :=
  !decide (p < L.length) && L.all (fun x => decide (x < T.length)) &&
    D.any (fun u => decide (T = u)) && D.all (row T L D)

private theorem row_iff {T L u : List ℕ} {D : List (List ℕ)} :
    row T L D u = true ↔ u = [] ∨
      ((∃ v ∈ D, ∃ x ∈ u, u = x :: v) ∧ (∃ v ∈ D, ∃ x ∈ u, u = v ++ [x])) ∧
      ∃ a ∈ D, (∃ x ∈ L, a.length ≤ x ∧ x < a.length + u.length) ∧
        ∃ b ∈ D, T = a ++ u ++ b := by
  simp [row, covered, marked, List.any_eq_true]

/-- Closing under deletion on both sides forces the dictionary to contain every factor. -/
private theorem contains_factors {T L : List ℕ} {D : List (List ℕ)}
    (hT : T ∈ D) (hr : ∀ u ∈ D, row T L D u = true) {u : List ℕ} (hu : u <:+: T) : u ∈ D := by
  obtain ⟨a, b, hab⟩ := hu
  have h : a ++ u ++ b ∈ D := hab.symm ▸ hT
  clear hab
  have hleft : u ++ b ∈ D := by
    induction a with
    | nil => simpa using h
    | cons x a ih =>
      apply ih
      rcases (row_iff.mp (hr _ h)) with he | ⟨⟨⟨v, hv, y, -, he⟩, -⟩, -⟩
      · cases he
      · have hv' : a ++ u ++ b = v := (List.cons.inj he).2
        rwa [hv']
  clear h
  induction b using List.reverseRecOn with
  | nil => simpa using hleft
  | append_singleton b x ih =>
    apply ih
    rw [← List.append_assoc] at hleft
    rcases row_iff.mp (hr _ hleft) with he | ⟨⟨-, v, hv, y, -, he⟩, -⟩
    · simp at he
    · exact (List.append_singleton_inj.mp he).1.symm ▸ hv

/-- The inclusive index convention converted to a factorization. -/
private theorem split_at_interval (T : List ℕ) {i j : ℕ} (hi : i ≤ j) (hj : j < T.length) :
    ∃ a b : List ℕ, T = a ++ substring T i j ++ b ∧ a.length = i ∧
      a.length + (substring T i j).length = j + 1 := by
  refine ⟨T.take i, (T.drop i).drop (j + 1 - i), ?_, ?_, ?_⟩
  · rw [substring, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take, min_eq_left (by omega)]
  · simp only [substring, List.length_take, List.length_drop]
    omega

private theorem read_factor {T a u b : List ℕ} (he : T = a ++ u ++ b) (hne : u ≠ []) :
    substring T a.length (a.length + u.length - 1) = u := by
  have hl : 0 < u.length := List.length_pos_iff.mpr hne
  rw [substring, he, List.append_assoc, List.drop_left,
    show a.length + u.length - 1 + 1 - a.length = u.length by omega, List.take_left]

private theorem check_sound {T L : List ℕ} {p : ℕ} {D : List (List ℕ)}
    (h : check T p L D = true) : MinimumStringAttractorFeasible (T, p) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hL⟩, u, hu, heq⟩, hr⟩ := h
  subst T
  refine ⟨L.toFinset, ⟨fun x hx => hL x (List.mem_toFinset.mp hx), ?_⟩,
    L.toFinset_card_le.trans hp⟩
  intro i j hi hj
  obtain ⟨a, b, he, ha, hl⟩ := split_at_interval u hi hj
  have hmem := contains_factors hu hr (u := substring u i j) ⟨a, b, he.symm⟩
  have hne : substring u i j ≠ [] := by
    intro hz
    rw [hz, List.length_nil] at hl
    omega
  obtain ⟨-, c, -, ⟨x, hx, hcx, hxe⟩, d, -, hd⟩ := (row_iff.mp (hr _ hmem)).resolve_left hne
  have hlen := congrArg List.length hd
  simp only [List.length_append] at hlen
  refine ⟨c.length, c.length + (substring u i j).length - 1, by omega, ?_,
    read_factor hd hne, x, List.mem_toFinset.mpr hx, hcx, by omega⟩
  change _ < u.length
  omega

/-- The complete dictionary consists of all prefixes of all suffixes. -/
private def dictionary (T : List ℕ) : List (List ℕ) := T.tails.flatMap List.inits

private theorem mem_dictionary {T u : List ℕ} : u ∈ dictionary T ↔ u <:+: T := by
  simp only [dictionary, List.mem_flatMap, List.mem_tails, List.mem_inits]
  constructor
  · rintro ⟨v, ⟨a, rfl⟩, b, rfl⟩
    exact ⟨a, b, List.append_assoc ..⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨u ++ b, ⟨a, (List.append_assoc ..).symm⟩, b, rfl⟩

private theorem check_complete {T : List ℕ} {Γ : Finset ℕ} {p : ℕ}
    (h : IsStringAttractor T Γ) (hp : Γ.card ≤ p) :
    check T p Γ.toList (dictionary T) = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Finset.length_toList, Finset.mem_toList]
  refine ⟨⟨⟨hp, h.1⟩, T, mem_dictionary.mpr ⟨[], [], by simp⟩, rfl⟩, ?_⟩
  intro u hu
  rw [row_iff]
  by_cases hn : u = []
  · exact Or.inl hn
  obtain ⟨a, b, he⟩ := mem_dictionary.mp hu
  refine Or.inr ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨v, mem_dictionary.mpr ⟨a ++ [x], b, by simpa [List.append_assoc] using he⟩,
      x, by simp, rfl⟩
  · refine ⟨u.dropLast, mem_dictionary.mpr ⟨a, [u.getLast hn] ++ b, ?_⟩,
      u.getLast hn, List.getLast_mem hn, (List.dropLast_append_getLast hn).symm⟩
    rw [← List.append_assoc, List.append_assoc a u.dropLast, List.dropLast_append_getLast, he]
  · have hl := congrArg List.length he
    simp only [List.length_append] at hl
    have hpos : 0 < u.length := List.length_pos_iff.mpr hn
    obtain ⟨i, j, hij, hj, hs, x, hx, hix, hxj⟩ :=
      h.2 a.length (a.length + u.length - 1) (by omega) (by omega)
    rw [read_factor he.symm hn] at hs
    obtain ⟨c, d, hd, hc, hcd⟩ := split_at_interval T hij hj
    rw [hs] at hd hcd
    refine ⟨c, mem_dictionary.mpr ⟨[], u ++ d, by simpa [List.append_assoc] using hd.symm⟩,
      ⟨x, Finset.mem_toList.mpr hx, by omega, by omega⟩, d, ?_, hd⟩
    exact mem_dictionary.mpr ⟨c ++ u, [], by simpa using hd.symm⟩

/-! ### Certificate size -/

private theorem dictionary_length (T : List ℕ) :
    (dictionary T).length ≤ (T.length + 1) ^ 2 := by
  rw [dictionary, List.length_flatMap, pow_two]
  have h := List.sum_le_length_nsmul (T.tails.map fun v => v.inits.length) (T.length + 1) (by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    rw [List.length_inits]
    exact Nat.add_le_add_right ((List.mem_tails _ _).mp hv).length_le 1)
  simpa only [List.length_map, List.length_tails, smul_eq_mul] using h

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in
  C 2 * (X * (C 2 * X + 1)) + 1 + (X + 1) ^ 2 * (C 6 * X + 1)

private theorem certificate_length {x : List Bool} {T : List ℕ} {p : ℕ} {Γ : Finset ℕ}
    (hx : bitDecode x = some (T, p)) (h : IsStringAttractor T Γ) :
    (bitEncode (Γ.toList, dictionary T)).length ≤ bound.eval x.length := by
  have hn := decoded_fst_list_length_le hx
  have hΓ : Γ ⊆ Finset.range T.length := fun i hi => Finset.mem_range.mpr (h.1 i hi)
  have hc : Γ.card ≤ T.length := by simpa using Finset.card_le_card hΓ
  have hm := bounded_nat_list_encode_length_le Γ.toList x.length
    (by rw [Finset.length_toList]; exact hc.trans hn)
    (fun i hi => (h.1 i (Finset.mem_toList.mp hi)).trans_le hn)
  have ht : (bitEncode T).length ≤ 3 * x.length := by
    obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts hx
    have := decoded_list_nat_encode_length_le hq
    rw [List.length_append, length_delimit]
    omega
  have hd := Decoded.list_bound ((dictionary_length T).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2)) fun _ hu =>
      (length_bitEncode_sublist (mem_dictionary.mp hu).sublist).trans ht
  refine (Decoded.pair_bound hm hd).trans ?_
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Decoded.listSize, Decoded.pairSize]
  exact le_of_eq (by ring)

/-! ### Polynomial-time checks on decoded words -/

variable {α : Type} [BitstringEncoding α] {u v : α → List ℕ}

private theorem readAppend (hu : Reads u) (hv : Reads v) : Reads (fun a => u a ++ v a) := by
  obtain ⟨_, hU, h₁⟩ := hu
  obtain ⟨_, hV, h₂⟩ := hv
  exact ⟨_, StreamScan.polyAppend hU hV, fun h =>
    InternalMacroDataCompressionFixedPointerCost.decoded_append (h₁ h) (h₂ h)⟩

-- Equality of the decoded letters, including when the two encodings use different padding.
private theorem checkWordEq (hu : Reads u) (hv : Reads v) : Checks (fun a => u a = v a) := by
  simp only [← List.forall₂_eq_eq_eq]
  exact BusRouting.Reads.zip (p := fun _ => Eq) hu hv
    (Checks.eq Reads.self.snd.fst Reads.self.snd.snd)

private theorem checkPoly : Checks (fun z : MinimumStringAttractorInstance × Certificate =>
    check z.1.1 z.1.2 z.2.1 z.2.2 = true) := by
  have h : Reads (fun z : MinimumStringAttractorInstance × Certificate => z) := Reads.self
  have ht := h.fst.fst
  have hl := h.snd.fst
  have hd := h.snd.snd
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, row_iff]
  apply Checks.and
  · apply Checks.and
    · apply Checks.and (Checks.lengthLe hl h.fst.snd)
      apply Checks.all hl
      exact Checks.lt Reads.self.snd (Decoded.Readable.len ht.lift)
    · apply Checks.any hd
      exact checkWordEq ht.lift Reads.self.snd
  apply Checks.all hd
  apply Checks.or (checkWordEq Reads.self.snd (Reads.const []))
  apply Checks.and
  · apply Checks.and
    · apply Checks.any hd.lift
      apply Checks.any Reads.self.fst.snd
      exact checkWordEq Reads.self.fst.fst.snd
        (BusRouting.Reads.cons Reads.self.snd Reads.self.fst.snd)
    · apply Checks.any hd.lift
      apply Checks.any Reads.self.fst.snd
      exact checkWordEq Reads.self.fst.fst.snd
        (BusRouting.Reads.snoc Reads.self.fst.snd Reads.self.snd)
  · apply Checks.any hd.lift
    apply Checks.and
    · apply Checks.any hl.lift.lift
      apply Checks.and
      · exact Decoded.Test.le (Decoded.Readable.len Reads.self.fst.snd) Reads.self.snd
      · exact Checks.lt Reads.self.snd (Decoded.Readable.add
          (Decoded.Readable.len Reads.self.fst.snd) (Decoded.Readable.len Reads.self.fst.fst.snd))
    · apply Checks.any hd.lift.lift
      exact checkWordEq ht.lift.lift.lift
        (readAppend (readAppend Reads.self.fst.snd Reads.self.fst.fst.snd) Reads.self.snd)

/-- **MINIMUM STRING ATTRACTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumStringAttractor_mem_NP :
    minimumStringAttractorDec ∈ Cslib.Complexity.NP := by
  classical
  have hword := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_checks (good := MinimumStringAttractorFeasible)
    (check := fun i c => check i.1 i.2 c.1 c.2 = true)
    (polyDecodable_prod hword polyDecodable_nat)
    (polyDecodable_prod hword (polyDecodable_list hword)) bound
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hi => ?_)
  · cases hx : bitDecode (α := MinimumStringAttractorInstance) x <;>
      simp [minimumStringAttractorDec, hx]
  · obtain ⟨T, p⟩ := i
    obtain ⟨Γ, hΓ, hp⟩ := hi
    exact ⟨(Γ.toList, dictionary T), check_complete hΓ hp, certificate_length hx hΓ⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
