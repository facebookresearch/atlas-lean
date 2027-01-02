/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Serial batching with chains and total completion time belongs to NP

A certificate is a list of batch numbers, read as one number per job; further entries are ignored.
The check on the decoded instance and certificate requires that the instance is well formed, that
every job has a positive number, that the numbers respect the precedence pairs and that the total
cost is at most the bound. The cost of a job is one set-up per number from one to its own, plus the
processing times of all jobs whose number is at most its own. When all numbers are positive, the
cost of a job is at least its completion time.

If an instance is well formed and feasible, then some list of batch numbers, each positive and at
most the number of jobs, passes the check, and the encoded length of this list is at most
quadratic in that of the instance. The shared theorem on verifiers for decoded values then gives
membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := ChainsSerialBatchingCompletionTimeInstance

/-! ### The check on decoded data -/

private def edge (es : List (ℕ × ℕ)) (a b : ℕ) : Bool := decide ((a, b) ∈ es)

private def immediate (js : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  edge es a b && js.all fun c => !(edge es a c && edge es c b)

-- For the list `js` of the numbers below `n`, the pairs `es` are a strict order on these numbers
-- that consists of chains.
private def chains (n : ℕ) (js : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun e => decide (e.1 < n) && decide (e.2 < n)) &&
  (js.all fun j => !edge es j j) &&
  (js.all fun j => js.all fun a => js.all fun b =>
    !(edge es j a && edge es a b && !edge es j b)) &&
  (js.all fun j => js.all fun a => js.all fun b =>
    !(immediate js es a j && immediate js es b j && !decide (a = b))) &&
  (js.all fun j => js.all fun a => js.all fun b =>
    !(immediate js es j a && immediate js es j b && !decide (a = b)))

-- The check of a list `bs` of batch numbers; a missing number is read as zero, which is rejected.
private def check : Inst × List ℕ → Bool
  | ((ps, es, s, K), bs) =>
    chains ps.length (List.range ps.length) es &&
    ((List.range ps.length).all fun j => decide (0 < bs.getD j 0)) &&
    ((List.range ps.length).all fun j => (List.range ps.length).all fun k =>
      !edge es j k || decide (bs.getD j 0 ≤ bs.getD k 0)) &&
    decide (((List.range ps.length).map fun j => s * bs.getD j 0 +
      ((List.range ps.length).map fun k =>
        if bs.getD k 0 ≤ bs.getD j 0 then ps.getD k 0 else 0).sum).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check chains immediate edge
  fun_prop

/-! ### Correctness of the check -/

private theorem all_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp [Fin.forall_iff]

private theorem sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j :=
  Finset.sum_range f

private theorem chains_iff (i : Inst) :
    chains i.1.length (List.range i.1.length) i.2.1 = true ↔ WellFormed i := by
  have strict : IsStrictOrder (Job i) (Prec i) ↔ (∀ j, ¬ Prec i j j) ∧
      ∀ j a b, Prec i j a → Prec i a b → Prec i j b :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  simp only [chains, immediate, edge, Bool.and_eq_true, List.all_eq_true (l := i.2.1), all_range,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, ← Fin.ext_iff, WellFormed, strict,
    ImmediatePredecessor, Prec, not_and, not_not, and_assoc, and_imp]

private def cost (i : Inst) (β : Job i → ℕ) (j : Job i) : ℕ :=
  i.2.2.1 * β j + ∑ k ∈ Finset.univ.filter (fun k => β k ≤ β j), processingTime i k

private theorem check_iff (i : Inst) (bs : List ℕ) : check (i, bs) = true ↔
    WellFormed i ∧ (∀ j : Job i, 0 < bs.getD j 0) ∧
      (∀ j k : Job i, Prec i j k → bs.getD j 0 ≤ bs.getD k 0) ∧
      ∑ j, cost i (fun j => bs.getD j 0) j ≤ i.2.2.2 := by
  simp only [check, Bool.and_eq_true, chains_iff, all_range, sum_range, edge, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, cost,
    Finset.sum_filter, processingTime, List.get_eq_getElem, Fin.is_lt, List.getD_eq_getElem,
    Prec, and_assoc]

private theorem cost_bound (i : Inst) (β : Job i → ℕ) (hβ : ∀ j, 0 < β j) (j : Job i) :
    completionTime i β j ≤ cost i β j := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have sub : ((Finset.univ.image β).filter fun b => b ≤ β j) ⊆ Finset.Icc 1 (β j) := by
    intro b hb
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨hβ k, hle⟩
  simpa using Finset.card_le_card sub

private theorem sound (i : Inst) (bs : List ℕ) (h : check (i, bs) = true) :
    WellFormed i ∧ ChainsSerialBatchingCompletionTimeFeasible i := by
  obtain ⟨hw, hpos, hm, ht⟩ := (check_iff i bs).mp h
  exact ⟨hw, _, hm, (Finset.sum_le_sum fun j _ => cost_bound i _ hpos j).trans ht⟩

/-! ### Certificates of feasible instances -/

private theorem compact {i : Inst} (hf : ChainsSerialBatchingCompletionTimeFeasible i) :
    ∃ β : Job i → ℕ, (∀ j, 0 < β j ∧ β j ≤ i.1.length) ∧
      (∀ j k, Prec i j k → β j ≤ β k) ∧ ∑ j, cost i β j ≤ i.2.2.2 := by
  obtain ⟨b, hb, ht⟩ := hf
  let s := Finset.univ.image b
  let through := fun j => s.filter fun c => c ≤ b j
  have mem (j) : b j ∈ through j := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_univ j), le_rfl⟩
  have sub (j k) (h : b j ≤ b k) : through j ⊆ through k :=
    Finset.monotone_filter_right _ fun _ _ h' => h'.trans h
  have rel (j k) : (through j).card ≤ (through k).card ↔ b j ≤ b k := by
    refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => Finset.card_le_card (sub j k h)⟩
    have hss : through k ⊂ through j :=
      ⟨sub k j hlt.le, fun h' => hlt.not_ge (Finset.mem_filter.mp (h' (mem j))).2⟩
    exact (Finset.card_lt_card hss).not_ge h
  refine ⟨fun j => (through j).card, fun j => ⟨Finset.card_pos.mpr ⟨_, mem j⟩, ?_⟩,
    fun j k h => (rel j k).mpr (hb j k h), ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp [Job]))
  · apply le_trans _ ht
    apply Finset.sum_le_sum
    intro j _
    simp only [cost, rel]
    exact le_rfl

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (2 n + 1)`.
private theorem complete (i : Inst)
    (h : WellFormed i ∧ ChainsSerialBatchingCompletionTimeFeasible i) :
    ∃ bs, check (i, bs) = true ∧ (bitEncode bs).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1)).eval (bitEncode i).length := by
  obtain ⟨β, hβ, hm, ht⟩ := compact h.2
  have hget (j : Job i) : (List.ofFn β).getD j 0 = β j := by simp
  refine ⟨List.ofFn β, (check_iff i _).mpr ?_, ?_⟩
  · simp only [hget]
    exact ⟨h.1, fun j => (hβ j).1, hm, ht⟩
  have hn : i.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun b hb => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact ((hβ j).2.trans hn).trans_lt Nat.lt_two_pow_self
  · simpa using hn

/-- **SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsSerialBatchingCompletionTime_mem_NP :
    chainsSerialBatchingCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ChainsSerialBatchingCompletionTimeFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check sound _ complete
  unfold chainsSerialBatchingCompletionTimeDec
  cases bitDecode (α := Inst) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
