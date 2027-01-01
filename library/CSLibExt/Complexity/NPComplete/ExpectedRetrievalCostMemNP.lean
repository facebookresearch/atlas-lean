/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EXPECTED RETRIEVAL COST belongs to NP

The verifier uses integer arithmetic to check a common denominator, the sector assignments
and the scaled record probabilities.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := ExpectedRetrievalCostInstance
private abbrev Pair := ℕ × ℕ
private abbrev Cert := ℕ × List Pair

private abbrev row (c : Cert) (r : ℕ) : Pair := c.2.getD r (0, 0)

private abbrev Matches (d : ℕ) (q t : Pair) : Prop :=
  0 < q.2 ∧ q.1 ≤ q.2 ∧ q.1 * d = t.2 * q.2

-- The arrival time and the first time after departure differ by the latency. Keeping
-- both sides separately lets the verifier use only addition, multiplication and comparison.
private abbrev arrival (m i j : ℕ) : ℕ := if i < j then j else m + j

private abbrev total (n : ℕ) (c : Cert) (g : ℕ → ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n,
    (row c r).2 * (row c s).2 * g (row c r).1 (row c s).1

private abbrev Valid (a : Inst) (c : Cert) : Prop :=
  c.2.length = a.1.length ∧ 0 < c.1 ∧ 0 < a.2.2 ∧ a.2.1 ≤ a.1.length ∧
  (∀ r ∈ List.range a.1.length,
    Matches c.1 (a.1.getD r (0, 0)) (row c r) ∧ (row c r).1 < a.2.1) ∧
  ∑ r ∈ Finset.range a.1.length, (row c r).2 = c.1 ∧
  (∀ j ∈ List.range a.1.length, j < a.2.1 → ∃ r ∈ List.range a.1.length, (row c r).1 = j) ∧
  total a.1.length c (arrival a.2.1) ≤
    c.1 * c.1 * a.2.2 + total a.1.length c (fun i _ => i + 1)

/-! ### Correctness of the integer checks -/

variable {a : Inst} {c : Cert}

private theorem Matches.scale {d : ℕ} {q t : Pair} (h : Matches d q t) :
    (t.2 : ℚ) = toRat q * d := by
  have hb : (q.2 : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  rw [toRat, div_mul_eq_mul_div, eq_div_iff hb]
  exact_mod_cast h.2.2.symm

private theorem normalized (hd : 0 < c.1)
    (h : ∀ r : Fin a.1.length, Matches c.1 a.1[r] (row c r)) :
    ∑ r ∈ Finset.range a.1.length, (row c r).2 = c.1 ↔ (a.1.map toRat).sum = 1 := by
  have hd' : (c.1 : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Finset.sum_range, ← Nat.cast_inj (R := ℚ), Nat.cast_sum, ← List.ofFn_getElem_eq_map,
    Fin.sum_ofFn]
  simp_rw [fun r => (h r).scale, Fin.getElem_fin]
  rw [← Finset.sum_mul, mul_eq_right₀ hd']

private theorem byRecord (f : Fin a.1.length → Fin a.2.1) (g : Fin a.2.1 → ℚ) :
    ∑ i, sectorProb a f i * g i = ∑ r, toRat a.1[r] * g (f r) := by
  simp only [sectorProb, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem costByRecord (f : Fin a.1.length → Fin a.2.1) :
    retrievalCost a f = ∑ r, ∑ s,
      toRat a.1[r] * toRat a.1[s] * latency a.2.1 (f r) (f s) := by
  unfold retrievalCost
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [byRecord]
  simp_rw [byRecord]

private theorem cost_iff (hd : 0 < c.1) (f : Fin a.1.length → Fin a.2.1)
    (hf : ∀ r : Fin a.1.length, (row c r).1 = (f r).val)
    (h : ∀ r : Fin a.1.length, Matches c.1 a.1[r] (row c r)) :
    total a.1.length c (arrival a.2.1) ≤
        c.1 * c.1 * a.2.2 + total a.1.length c (fun i _ => i + 1) ↔
      retrievalCost a f ≤ a.2.2 := by
  have step (i j : Fin a.2.1) : arrival a.2.1 i j = latency a.2.1 i j + (i.val + 1) := by
    unfold arrival latency
    split <;> omega
  have e : (total a.1.length c (arrival a.2.1) : ℚ) =
      (c.1 : ℚ) * c.1 * retrievalCost a f + total a.1.length c (fun i _ => i + 1) := by
    rw [costByRecord]
    simp only [total, Finset.sum_range, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hf r, hf s, step]
    push_cast
    rw [(h r).scale, (h s).scale]
    ring
  have hp : 0 < (c.1 : ℚ) * c.1 := by positivity
  rw [← Nat.cast_le (α := ℚ), e, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hp]

private theorem sound (hc : Valid a c) : WellFormed a ∧ ExpectedRetrievalCostFeasible a := by
  obtain ⟨-, hd, hk, hm, rows, hs, cover, cost⟩ := hc
  replace rows (r : Fin a.1.length) := rows r (List.mem_range.mpr r.isLt)
  have h (r : Fin a.1.length) : Matches c.1 a.1[r] (row c r) := by
    simpa only [List.getD_eq_getElem _ _ r.isLt, Fin.getElem_fin] using (rows r).1
  let f : Fin a.1.length → Fin a.2.1 := fun r => ⟨(row c r).1, (rows r).2⟩
  refine ⟨⟨?_, (normalized hd h).mp hs, hk⟩, f, ?_, (cost_iff hd f (fun _ => rfl) h).mp cost⟩
  · intro q hq
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨(h r).1, (h r).2.1⟩
  · intro j
    obtain ⟨r, hn, hr⟩ := cover j (List.mem_range.mpr (j.isLt.trans_le hm)) j.isLt
    exact ⟨⟨r, List.mem_range.mp hn⟩, Fin.ext hr⟩

/-! ### A common denominator with a short binary encoding -/

private def denom (l : List Pair) := (l.map Prod.snd).prod

private theorem denom_size (l : List Pair) : (denom l).size ≤ (bitEncode l).length + 1 := by
  refine Nat.size_le.mpr ?_
  induction l with
  | nil => decide
  | cons q l ih =>
    refine (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self q.2) ih).trans_le ?_
    rw [← pow_add, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.pow_le_pow_right two_pos (by omega)

private theorem short (t : Fin a.1.length → Pair)
    (ht : ∀ r, (t r).1 < a.1.length ∧ (t r).2 ≤ denom a.1) :
    (bitEncode (denom a.1, List.ofFn t)).length ≤ 16 * ((bitEncode a).length + 1) ^ 2 := by
  have hx := PolyRaw.length_encode_fst_le a
  have hn := (PolyRaw.length_le_encode_list a.1).trans hx
  have hd := denom_size a.1
  have hb := PolyRaw.length_encode_list_le (List.ofFn t) (4 * (bitEncode a).length + 2) (by
    intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le.mpr (((ht r).1.trans_le hn).trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le_size (ht r).2
    omega)
  rw [List.length_ofFn] at hb
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right (2 * (4 * (bitEncode a).length + 2) + 1) hn]

private theorem complete (hw : WellFormed a) (ha : ExpectedRetrievalCostFeasible a) :
    ∃ c : Cert, Valid a c ∧ (bitEncode c).length ≤ 16 * ((bitEncode a).length + 1) ^ 2 := by
  obtain ⟨f, surj, cost⟩ := ha
  have hm : a.2.1 ≤ a.1.length := by simpa using Fintype.card_le_of_surjective f surj
  let d := denom a.1
  have hd : 0 < d := by
    apply List.prod_pos
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact (hw.1 q hq).1
  let t := fun r : Fin a.1.length => ((f r).val, a.1[r].1 * (d / a.1[r].2))
  let c : Cert := (d, List.ofFn t)
  have lookup (r : Fin a.1.length) : row c r = t r := by
    simp [row, c, r.isLt]
  have scale (r : Fin a.1.length) : Matches d a.1[r] (t r) ∧ (t r).2 ≤ d := by
    obtain ⟨hb, hab⟩ := hw.1 _ (List.get_mem a.1 r)
    have dvd : a.1[r].2 ∣ d := List.dvd_prod (List.mem_map_of_mem (List.get_mem a.1 r))
    refine ⟨⟨hb, hab, ?_⟩, ?_⟩
    · simp only [t, mul_assoc, Nat.div_mul_cancel dvd]
    · exact (Nat.mul_le_mul_right _ hab).trans_eq (Nat.mul_div_cancel' dvd)
  have h (r : Fin a.1.length) : Matches c.1 a.1[r] (row c r) := lookup r ▸ (scale r).1
  have hf (r : Fin a.1.length) : (row c r).1 = (f r).val := by rw [lookup]
  refine ⟨c, ⟨List.length_ofFn, hd, hw.2.2, hm, ?_, (normalized hd h).mpr hw.2.1, ?_,
    (cost_iff hd f hf h).mpr cost⟩, short t fun r => ⟨(f r).isLt.trans_le hm, (scale r).2⟩⟩
  · intro r hr
    lift r to Fin a.1.length using List.mem_range.mp hr
    rw [List.getD_eq_getElem _ _ r.isLt]
    exact ⟨h r, (hf r).trans_lt (f r).isLt⟩
  · intro j _ hj
    obtain ⟨r, hr⟩ := surj ⟨j, hj⟩
    exact ⟨r, List.mem_range.mpr r.isLt, (hf r).trans (congrArg Fin.val hr)⟩

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **EXPECTED RETRIEVAL COST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem expectedRetrievalCost_mem_NP :
    expectedRetrievalCostDec ∈ Cslib.Complexity.NP := by
  have sum (n : ℕ) (f : ℕ → ℕ) : ∑ r ∈ Finset.range n, f r = ((List.range n).map f).sum := rfl
  have test : PolyRaw fun p : Inst × Cert => decide (Valid p.1 p.2) := by
    simp only [Valid, total, Matches, arrival, row, sum, ↓List.decide_forall_mem,
      ↓List.decide_exists_mem, Bool.decide_and, decide_implies, dite_eq_ite]
    fun_prop
  have q := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have q' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun a => WellFormed a ∧ ExpectedRetrievalCostFeasible a)
    (polyCanonical_prod (polyCanonical_list q) q) (polyDecodable_prod (polyDecodable_list q') q')
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list q))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list q')) (fun x => ?_) test
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) ?_
  · unfold expectedRetrievalCostDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro a ⟨hw, ha⟩
    obtain ⟨c, hc, hlen⟩ := complete hw ha
    exact ⟨c, decide_eq_true hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost
