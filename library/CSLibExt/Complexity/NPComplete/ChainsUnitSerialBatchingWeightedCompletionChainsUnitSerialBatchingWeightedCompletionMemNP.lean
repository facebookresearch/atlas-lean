/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unit-time serial batching with chain precedence belongs to NP

The certificate is a list with a batch number for each job. The verifier checks, on the decoded
instance, that the instance is well formed, that the batch numbers respect the precedence relation,
and that the total weighted cost is within the bound, where a job in batch `b` pays its weight times
`b + 1` set-up times plus the number of jobs in batches up to `b`. For a well-formed feasible
instance, numbering the occupied batches of a feasible schedule in order gives an accepted
certificate whose encoded length is at most `n (2 n + 1)`, where `n` is the encoded length of the
instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

open BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop
open ChainsSerialBatchingCompletionTime (Job Prec ImmediatePredecessor processingTime
  completionTime)

private abbrev Inst := ChainsUnitSerialBatchingWeightedCompletionInstance

/-! ### The check on decoded data -/

-- Whether `(a, b)` is listed in `es` and no `c < ps.length` has both `(a, c)` and `(c, b)` listed.
private def immediate (ps : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ es) && (List.range ps.length).all fun c =>
    !(decide ((a, c) ∈ es) && decide ((c, b) ∈ es))

-- Whether the processing times `ps` and the pairs `es` satisfy the well-formedness condition of
-- `1|chains; s-batch|∑ Cᵢ`.
private def chainsCheck (ps : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (es.all fun e => decide (e.1 < ps.length) && decide (e.2 < ps.length)) &&
  ((List.range ps.length).all fun a => !decide ((a, a) ∈ es)) &&
  ((List.range ps.length).all fun a => (List.range ps.length).all fun b =>
    (List.range ps.length).all fun c =>
      (!(decide ((a, b) ∈ es) && decide ((b, c) ∈ es)) || decide ((a, c) ∈ es)) &&
      (!(immediate ps es b a && immediate ps es c a) || decide (b = c)) &&
      (!(immediate ps es a b && immediate ps es a c) || decide (b = c)))

-- The weighted cost of the batch numbers `bs`, read as `0` where missing: job `j` in batch `b` pays
-- its weight times `s * (b + 1)` plus the number of jobs in batches up to `b`.
private def cost (i : Inst) (bs : List ℕ) : ℕ :=
  ((List.range i.1.1.length).map fun j => i.2.getD j 0 * (i.1.2.2.1 * (bs.getD j 0 + 1) +
    ((List.range i.1.1.length).map fun k => if bs.getD k 0 ≤ bs.getD j 0 then 1 else 0).sum)).sum

-- Whether the instance `z.1` is well formed, the batch numbers `z.2` (read as `0` where missing) do
-- not decrease along listed pairs, and their weighted cost is at most the bound of `z.1`.
private def check (z : Inst × List ℕ) : Bool :=
  chainsCheck z.1.1.1 z.1.1.2.1 && (z.1.1.1.all fun p => decide (p = 1)) &&
  decide (z.1.2.length = z.1.1.1.length) &&
  (z.1.1.2.1.all fun e => decide (z.2.getD e.1 0 ≤ z.2.getD e.2 0)) &&
  decide (cost z.1 z.2 ≤ z.1.1.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check chainsCheck immediate cost
  fun_prop

private theorem immediate_iff (i : Inst) (a b : Job i.1) :
    immediate i.1.1 i.1.2.1 a b = true ↔ ImmediatePredecessor i.1 a b := by
  simp [immediate, ImmediatePredecessor, Prec, Fin.forall_iff, ← imp_iff_not_or]

private theorem chainsCheck_iff (i : Inst) :
    chainsCheck i.1.1 i.1.2.1 = true ↔ ChainsSerialBatchingCompletionTime.WellFormed i.1 := by
  have h (P : ℕ → Prop) : (∀ a < i.1.1.length, P a) ↔ ∀ a : Job i.1, P a :=
    ⟨fun h a => h a a.isLt, fun h a ha => h ⟨a, ha⟩⟩
  simp only [chainsCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, h, immediate_iff, ← Fin.ext_iff,
    ← imp_iff_not_or, and_imp]
  constructor
  · rintro ⟨⟨hb, hi⟩, h⟩
    exact ⟨hb, { irrefl := hi, trans := fun a b c => (h a b c).1.1 },
      fun a b c => (h a b c).1.2, fun a b c => (h a b c).2⟩
  · rintro ⟨hb, ho, hp, hs⟩
    exact ⟨⟨hb, ho.irrefl⟩, fun a b c => ⟨⟨ho.trans a b c, hp a b c⟩, hs a b c⟩⟩

/-! ### Soundness and completeness -/

-- For unit processing times, `cost` is a sum over the jobs in which job `j` pays its weight times
-- `s * (b j + 1)` plus the processing times of the jobs in batches up to `b j`, where `b` lists the
-- batch numbers.
private theorem cost_eq {i : Inst} (hu : ∀ p ∈ i.1.1, p = 1) {bs : List ℕ} {b : Job i.1 → ℕ}
    (hb : ∀ j : Job i.1, bs.getD j 0 = b j) :
    cost i bs = ∑ j, weight i j * (i.1.2.2.1 * (b j + 1) +
      ∑ k ∈ Finset.univ.filter (fun k => b k ≤ b j), processingTime i.1 k) := by
  refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hb, Finset.sum_filter, weight]
  congr 2
  refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hb, show processingTime i.1 k = 1 from hu _ (List.get_mem _ k)]

private theorem sound (i : Inst) (bs : List ℕ) (h : check (i, bs) = true) :
    WellFormed i ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, chainsCheck_iff] at h
  obtain ⟨⟨⟨⟨hw, hu⟩, hl⟩, hp⟩, hK⟩ := h
  refine ⟨⟨hw, hu, hl⟩, fun j => bs.getD j 0, fun j k hjk => hp _ hjk, ?_⟩
  rw [cost_eq hu fun _ => rfl] at hK
  refine (Finset.sum_le_sum fun j _ => ?_).trans hK
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  exact (Finset.card_le_card fun t ht => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)).trans_eq (Finset.card_range _)

-- Every batching `b` of `n` jobs has a renumbering `r` by numbers below `n` that keeps the order of
-- the batches, such that `r j + 1` is the number of occupied batches up to that of job `j`.
private theorem rankBatches {n : ℕ} (b : Fin n → ℕ) :
    ∃ r : Fin n → ℕ, (∀ j k, r j ≤ r k ↔ b j ≤ b k) ∧
      ∀ j, r j < n ∧ r j + 1 = ((Finset.univ.image b).filter fun t => t ≤ b j).card := by
  have next (j : Fin n) : ((Finset.univ.image b).filter fun t => t < b j).card + 1 =
      ((Finset.univ.image b).filter fun t => t ≤ b j).card := by
    rw [← Finset.card_insert_of_notMem (a := b j) (by simp)]
    congr 1
    ext t
    simp only [Finset.mem_insert, Finset.mem_filter, le_iff_eq_or_lt]
    aesop
  refine ⟨fun j => ((Finset.univ.image b).filter fun t => t < b j).card,
    fun j k => ⟨fun h => ?_, fun h => ?_⟩, fun j => ⟨?_, next j⟩⟩
  · by_contra! hkj
    exact h.not_gt ((next k).trans_le (Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ ht => lt_of_le_of_lt ht hkj)))
  · exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ht => lt_of_lt_of_le ht h)
  · have := (Finset.card_filter_le (Finset.univ.image b) fun t => t ≤ b j).trans
      Finset.card_image_le
    rw [← next, Finset.card_univ, Fintype.card_fin] at this
    exact this

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (2 n + 1)`.
private theorem complete (i : Inst)
    (h : WellFormed i ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible i) :
    ∃ bs, check (i, bs) = true ∧ (bitEncode bs).length ≤
      (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨⟨hw, hu, hl⟩, b, hp, hK⟩ := h
  obtain ⟨r, horder, hr⟩ := rankBatches b
  have hget (j : Job i.1) : (List.ofFn r).getD j 0 = r j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn r, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, chainsCheck_iff]
    refine ⟨⟨⟨⟨hw, hu⟩, hl⟩, fun e he => ?_⟩, ?_⟩
    · obtain ⟨h₁, h₂⟩ := hw.1 e he
      rw [hget ⟨_, h₁⟩, hget ⟨_, h₂⟩, horder]
      exact hp _ _ he
    · rw [cost_eq hu hget]
      simpa only [horder, (hr _).2, completionTime] using hK
  · have hn : i.1.1.length ≤ (bitEncode i).length := by
      have := length_le_length_bitEncode i.1.1
      simp only [length_bitEncode_prod]
      omega
    refine (length_bitEncode_list_le (m := (bitEncode i).length) fun t ht => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self _).trans ((hr j).1.le.trans hn)
    · simpa only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one] using Nat.mul_le_mul_right _ hn

/-- **SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION
TIME belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem chainsUnitSerialBatchingWeightedCompletion_mem_NP :
    chainsUnitSerialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn)))
      (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn)))
      (polyDecodable_list dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check sound _ complete
  unfold chainsUnitSerialBatchingWeightedCompletionDec
  cases bitDecode (α := Inst) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
