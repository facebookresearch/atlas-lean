/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Algebra.BigOperators.Fin

/-!
# PARTIALLY ORDERED KNAPSACK belongs to NP

The certificate of a set `U'` of elements is its mask, with one bit per element, true at the
elements of `U'`, followed by the total size `P` and the total value `T` of `U'`. The check
`check i c` reads a mask of any length: a missing bit counts as false, and the bits past the last
element are ignored. It asks that the instance is well formed (the order pairs name elements, no
pair is `(a, a)`, the listed relation is transitive, and the sizes, the values, `B` and `K` are
positive), that `U'` contains `uₐ` whenever it contains `u_b`, for each order pair `(a, b)`, that
the sizes and the values of the elements of `U'` sum to `P` and `T`, and that `P ≤ B` and `K ≤ T`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible `U'`, and a well-formed instance with a feasible `U'` passes the certificate of `U'`,
  which has at most `12 |x| + 2` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `checkPoly`: decoded list tests check the order and mask. `checksPickedSum` uses the
  SUBSET-SUM verifier on the sizes and on the values, with the same mask for both sums.
* `partiallyOrderedKnapsack_mem_NP`: PARTIALLY ORDERED KNAPSACK belongs to NP.

The layout of `check`, `certificateOf`, `check_sound`, `check_complete` and
`length_certificateOf_le_of_decode` follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_id isPolyTime_const)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode bitEncode_cons_eq_encodeSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open DecodedInputTests

/-! ### The check on decoded instances -/

/-- The certificate: the mask of the chosen elements, their total size and their total value. -/
private abbrev Certificate := List Bool × ℕ × ℕ

/-- An order pair names two of the `n` elements. -/
private def pairOk (n : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 < n) && decide (p.2 < n)

/-- The order pairs `o` list `(p.1, q.2)` when `p.2 = q.1`. -/
private def transOk (o : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  !decide (p.2 = q.1) || o.any fun r => decide (r.1 = p.1) && decide (r.2 = q.2)

/-- The mask `m` keeps `p.1` when it keeps `p.2`. -/
private def closedOk (m : List Bool) (p : ℕ × ℕ) : Bool := !m.getD p.2 false || m.getD p.1 false

/-- The check of a certificate against a decoded instance. -/
private def check (i : PartiallyOrderedKnapsackInstance) (c : Certificate) : Bool :=
  i.2.1.all (pairOk i.1.length) && i.2.1.all (fun p => !decide (p.1 = p.2)) &&
    i.2.1.all (fun p => i.2.1.all (transOk i.2.1 p)) &&
    i.1.all (fun u => !decide (u.1 = 0) && !decide (u.2 = 0)) &&
    !decide (i.2.2.1 = 0) && !decide (i.2.2.2 = 0) && i.2.1.all (closedOk c.1) &&
    decide ((pick (i.1.map Prod.fst) c.1).sum = c.2.1) &&
    decide ((pick (i.1.map Prod.snd) c.1).sum = c.2.2) &&
    !decide (i.2.2.1 < c.2.1) && !decide (c.2.2 < i.2.2.2)

/-- The numbers that a mask `m` chooses from the list `items.map f` sum to the sum of `f` over the
elements `u` with `m.getD u false = true`. -/
private theorem sum_pick_map (f : ℕ × ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (m : List Bool), (pick (items.map f) m).sum =
      ∑ u ∈ Finset.univ.filter (fun u : Fin items.length => m.getD u false = true),
        f (items.get u)
  | [], m => by simp [pick]
  | a :: items, m => by
    rw [Finset.sum_filter]
    change _ = ∑ u : Fin (items.length + 1),
      if m.getD u false = true then f ((a :: items).get u) else 0
    rw [Fin.sum_univ_succ]
    have ih := sum_pick_map f items m.tail
    rw [Finset.sum_filter] at ih
    cases m with
    | nil => simp_all [pick]
    | cons b m => cases b <;> simp_all [pick]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible set. -/
private theorem check_sound {i : PartiallyOrderedKnapsackInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PartiallyOrderedKnapsackFeasible i := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨m, P, T⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrange, hirr⟩, htrans⟩, hpos⟩, hB⟩, hK⟩, hclosed⟩, hP⟩, hT⟩, hPB⟩, hKT⟩ := h
  have hstrict : IsStrictOrder (Fin items.length) (Precedes (items, o, B, K)) :=
    { irrefl := fun a ha => hirr _ ha rfl
      trans := fun a b c hab hbc => by
        have := htrans _ hab _ hbc
        simp only [transOk, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨r, hr, h₁, h₂⟩ := this
        have hr' : r = ((a : ℕ), (c : ℕ)) := Prod.ext h₁ h₂
        change ((a : ℕ), (c : ℕ)) ∈ o
        rw [← hr']
        exact hr }
  refine ⟨⟨fun p hp => ?_, hstrict, fun u hu => ?_, Nat.pos_of_ne_zero hB,
    Nat.pos_of_ne_zero hK⟩, ?_⟩
  · simpa [pairOk] using hrange p hp
  · exact ⟨Nat.pos_of_ne_zero (hpos u hu).1, Nat.pos_of_ne_zero (hpos u hu).2⟩
  · refine ⟨Finset.univ.filter fun u : Fin items.length => m.getD u false = true,
      fun u hu u' hu' => ?_, ?_, ?_⟩
    · have := hclosed _ hu'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simp only [closedOk, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · rw [hu] at h
        exact absurd h (by decide)
      · exact h
    · rw [← hP] at hPB
      simpa [sum_pick_map, size] using hPB
    · rw [← hT] at hKT
      simpa [sum_pick_map, value] using hKT

/-- The certificate of a set `S` of elements: its mask, its total size and its total value. -/
private def certificateOf (i : PartiallyOrderedKnapsackInstance) (S : Finset (Fin i.1.length)) :
    Certificate :=
  (List.ofFn fun u => decide (u ∈ S), ∑ u ∈ S, size i u, ∑ u ∈ S, value i u)

private theorem getD_ofFn_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (List.ofFn fun v => decide (v ∈ S)).getD u false = decide (u ∈ S) := by
  simp [List.getD_eq_getElem?_getD]

private theorem filter_getD_ofFn {n : ℕ} (S : Finset (Fin n)) :
    Finset.univ.filter (fun u : Fin n => (List.ofFn fun v => decide (v ∈ S)).getD u false = true) =
      S := by
  ext u
  simp

/-- **Completeness.** A well-formed instance with a feasible set `S` passes the certificate of
`S`. -/
private theorem check_complete {i : PartiallyOrderedKnapsackInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1.length)} (hS : ∀ u ∈ S, ∀ u', Precedes i u' u → u' ∈ S)
    (hB : ∑ u ∈ S, size i u ≤ i.2.2.1) (hK : i.2.2.2 ≤ ∑ u ∈ S, value i u) :
    check i (certificateOf i S) = true := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨hrange, hstrict, hpos, hB0, hK0⟩ := hw
  dsimp only [check, certificateOf] at hB hK hrange hpos hB0 hK0 ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, not_lt]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hB0.ne'⟩, hK0.ne'⟩, ?_⟩, ?_⟩, ?_⟩, hB⟩, hK⟩
  · intro p hp
    simpa [pairOk] using hrange p hp
  · rintro ⟨a, b⟩ hp (rfl : a = b)
    exact hstrict.irrefl ⟨a, (hrange _ hp).1⟩ hp
  · rintro ⟨a, b⟩ hp ⟨b', d⟩ hq
    simp only [transOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hbb : b = b'
    · subst hbb
      right
      have hp' := hrange _ hp
      have hq' := hrange _ hq
      exact ⟨(a, d), hstrict.trans ⟨a, hp'.1⟩ ⟨b, hp'.2⟩ ⟨d, hq'.2⟩ hp hq, rfl, rfl⟩
    · exact Or.inl hbb
  · intro u hu
    exact ⟨(hpos u hu).1.ne', (hpos u hu).2.ne'⟩
  · rintro ⟨a, b⟩ hp
    have h := hrange _ hp
    have e₁ := getD_ofFn_mem S ⟨a, h.1⟩
    have e₂ := getD_ofFn_mem S ⟨b, h.2⟩
    simp only [closedOk, e₁, e₂, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases h₂ : (⟨b, h.2⟩ : Fin items.length) ∈ S
    · exact Or.inr (hS _ h₂ _ hp)
    · exact Or.inl h₂
  · rw [sum_pick_map, filter_getD_ofFn]
    rfl
  · rw [sum_pick_map, filter_getD_ofFn]
    rfl

/-! ### Polynomial-time check -/

-- Project the sizes or the values and encode the target together with that list. Decoding
-- before the projection gives the canonical SUBSET-SUM input even for noncanonical numerals.
private theorem checksPickedSum {f : ℕ × ℕ → ℕ} (hf : IsPolyTime f) :
    Checks (fun z : PartiallyOrderedKnapsackInstance × Certificate =>
      (pick (z.1.1.map f) z.2.1).sum = f z.2.2) := by
  have h : IsPolyTime (fun z : PartiallyOrderedKnapsackInstance × Certificate => z) :=
    isPolyTime_id
  have hnums := polyListMap (g := fun p : Bool × ℕ × ℕ => f p.2)
    (isPolyTime_const false) (polyFst (polyFst h)) ((polySnd isPolyTime_id).comp hf)
  have ht := (polySnd (polySnd h)).comp hf
  have hss := (polyProd ((polyProd ht hnums).comp polyEncode) (polyFst (polySnd h))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  refine ⟨_, polyDecodeThen hss false, ?_⟩
  intro w z hw
  rw [hw, Option.elim_some]
  change ssCheck (bitEncode (f z.2.2 :: z.1.1.map f)) z.2.1 = true ↔ _
  rw [bitEncode_cons_eq_encodeSS, ssCheck_encode]

private theorem checkPoly :
    Checks (fun z : PartiallyOrderedKnapsackInstance × Certificate => check z.1 z.2 = true) := by
  have h : Reads (fun z : PartiallyOrderedKnapsackInstance × Certificate => z) := Reads.self
  have hi := h.fst.fst
  have ho := h.fst.snd.fst
  have hB := h.fst.snd.snd.fst
  have hK := h.fst.snd.snd.snd
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, and_assoc, not_lt]
  apply Checks.and
  · apply Checks.all ho
    simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq]
    exact (Checks.and (Decoded.Reads.ltLen Reads.self.snd.fst hi.lift)
      (Decoded.Reads.ltLen Reads.self.snd.snd hi.lift))
  apply Checks.and
  · apply Checks.all ho
    exact (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
  apply Checks.and
  · apply Checks.all ho
    apply Checks.all ho.lift
    simp only [transOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← Prod.mk.injEq, Prod.mk.eta,
      exists_eq_right, ← imp_iff_not_or]
    apply Checks.imp (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.fst)
    exact Checks.edge ho.lift.lift Reads.self.fst.snd.fst Reads.self.snd.snd
  apply Checks.and
  · apply Checks.all hi
    exact (Checks.eq Reads.self.snd.fst (Reads.const 0)).not.and
      (Checks.eq Reads.self.snd.snd (Reads.const 0)).not
  apply Checks.and (Checks.eq hB (Reads.const 0)).not
  apply Checks.and (Checks.eq hK (Reads.const 0)).not
  apply Checks.and
  · apply Checks.all ho
    have hbit {α : Type} [inst : BitstringEncoding α] {m : α → List Bool} {j : α → ℕ}
        (hm : Reads m) (hj : Reads j) : Checks (fun z => (m z).getD (j z) false = true) := by
      obtain ⟨_, hp, he⟩ := Decoded.Reads.getD hm hj false
      exact ⟨_, polyHead hp, fun hx => by rw [bool_eq_of_decode (he _ _ hx)]; rfl⟩
    simp only [closedOk, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
    exact (hbit h.snd.fst.lift Reads.self.snd.snd).not.or (hbit h.snd.fst.lift Reads.self.snd.fst)
  apply Checks.and (checksPickedSum (polyFst isPolyTime_id))
  apply Checks.and (checksPickedSum (polySnd isPolyTime_id))
  exact Checks.and (Decoded.Reads.le h.snd.snd.fst hB) (Decoded.Reads.le hK h.snd.snd.snd)

/-! ### The certificate is short -/

-- Follows the induction of the private `size_sum_le` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, for a different bound.
private theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map Nat.size).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := size_add_le a l.sum
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

/-- **The certificate is short.** The certificate of a set of elements of an instance decoded from
`x` has at most `12 |x| + 2` bits. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : PartiallyOrderedKnapsackInstance} (hx : bitDecode x = some i)
    (S : Finset (Fin i.1.length)) :
    (bitEncode (certificateOf i S)).length ≤ 12 * x.length + 2 := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨Ip, r, rfl, hIp, -⟩ := decoded_pair_parts hx
  have hpair (b : List Bool) (u : ℕ × ℕ) (hb : bitDecode b = some u) :
      u.1.size ≤ b.length ∧ u.2.size ≤ b.length := by
    obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hb
    have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    have h₂ := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
    simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat p = u.1 from Option.some.inj hp,
      show decodeNat q = u.2 from Option.some.inj hq] at h₁ h₂
    simp only [List.length_append, length_delimit]
    omega
  have hn := decoded_list_length_le hIp
  have hs := sum_le_of_decode (fun u => u.1.size) (fun b u hb => (hpair b u hb).1) hIp
  have hv := sum_le_of_decode (fun u => u.2.size) (fun b u hb => (hpair b u hb).2) hIp
  have hsub (f : ℕ × ℕ → ℕ) (g : Fin (items, o, B, K).1.length → ℕ)
      (hg : ∀ u, g u = f (items.get u)) :
      (∑ u ∈ S, g u).size ≤ (items.map fun u => (f u).size).sum + items.length := by
    have e : ∑ u ∈ S, g u = (pick (items.map f) (List.ofFn fun u => decide (u ∈ S))).sum := by
      rw [sum_pick_map, filter_getD_ofFn]
      exact Finset.sum_congr rfl fun u _ => hg u
    have h₁ : ∑ u ∈ S, g u ≤ (items.map f).sum := by
      rw [e]
      exact (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
    refine (Nat.size_le_size h₁).trans ?_
    simpa only [List.map_map, Function.comp_def, List.length_map] using size_sum_le (items.map f)
  have hP := hsub Prod.fst (size (items, o, B, K)) fun _ => rfl
  have hT := hsub Prod.snd (value (items, o, B, K)) fun _ => rfl
  simp only [certificateOf, length_bitEncode_prod, length_bitEncode_bits, List.length_ofFn,
    BinaryNatEncoding.length_bitEncode, List.length_append, length_delimit]
  generalize ∑ u ∈ S, size (items, o, B, K) u = P at hP ⊢
  generalize ∑ u ∈ S, value (items, o, B, K) u = T at hT ⊢
  omega

/-- **PARTIALLY ORDERED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partiallyOrderedKnapsack_mem_NP :
    partiallyOrderedKnapsackDec ∈ Cslib.Complexity.NP := by
  classical
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list hp
  have hi : PolyDecodable PartiallyOrderedKnapsackInstance :=
    polyDecodable_prod hl (polyDecodable_prod hl hp)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) hp
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ PartiallyOrderedKnapsackFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 12 * Polynomial.X + Polynomial.C 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := PartiallyOrderedKnapsackInstance) x <;>
      simp [partiallyOrderedKnapsackDec, hx]
  · rintro x i hx ⟨hw, S, hS, hB, hK⟩
    exact ⟨_, check_complete hw hS hB hK, by simpa using length_certificateOf_le_of_decode hx S⟩

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
