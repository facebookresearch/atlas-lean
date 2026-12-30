/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP

This module proves that the two-machine unit-time no-wait job shop with total weighted completion
time belongs to NP (`twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open ResourceConstrainedScheduling (size_decodeNat_le decodeNat_eq_of_decode)

/-! ### The check on decoded instances and start times -/

-- Two jobs `((μ, n, w), S)` with their start times never use the same machine at the same time:
-- their intervals `[S, S + n)` are disjoint, or `μ + S` has different parities.
private def apart (a b : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  !decide (b.2 < a.2 + a.1.2.1) || !decide (a.2 < b.2 + b.1.2.1) ||
    !decide ((a.1.1 + a.2) % 2 = (b.1.1 + b.2) % 2)

private def allTrue (l : List Bool) : Bool := l.foldl (fun x y => x && y) true

-- The total weighted completion time of jobs with their start times, added to `c`.
private def cost (c : ℕ) (l : List ((ℕ × ℕ × ℕ) × ℕ)) : ℕ :=
  l.foldl (fun s p => s + p.1.2.2 * (p.2 + p.1.2.1)) c

-- The certificate is the list of the start times of the jobs' first operations.
private def check (q : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ) : Bool :=
  allTrue (q.1.1.map fun job => (decide (job.1 = 1) || decide (job.1 = 2)) &&
      decide (0 < job.2.1)) &&
    decide (q.2.length = q.1.1.length) &&
    allTrue (((q.1.1.zip q.2).zipIdx).flatMap fun a =>
      ((q.1.1.zip q.2).zipIdx).map fun b => decide (a.2 = b.2) || apart a.1 b.1) &&
    !decide (q.1.2 < cost 0 (q.1.1.zip q.2))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ)
    (delimit q.1 ++ q.2)).elim false check

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyAllTrue : PolyRaw allTrue := by
  have h := PolyRaw.foldl (f := fun p : Bool × Bool => p.1 && p.2)
    (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd) 1 fun c l => by
      simp [PolyRaw.encode_bool]
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) PolyRaw.id) h).congr fun l => rfl

end Poly

-- The total grows by at most the encoding of the list, in bits.
private theorem cost_succ_le (c : ℕ) (l : List ((ℕ × ℕ × ℕ) × ℕ)) :
    cost c l + 1 ≤ (c + 1) * 2 ^ (bitEncode l).length := by
  induction l generalizing c with
  | nil => simp [cost, Nat.one_le_two_pow]
  | cons p l ih =>
    obtain ⟨⟨μ, n, w⟩, S⟩ := p
    have h := ih (c + w * (S + n))
    have hw := Nat.lt_size_self w
    have hS := Nat.lt_size_self S
    have hn := Nat.lt_size_self n
    have hp : (bitEncode (((μ, n, w), S) : (ℕ × ℕ × ℕ) × ℕ)).length =
        2 * (2 * μ.size + 1 + (2 * n.size + 1 + w.size)) + 1 + S.size := by
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit, PolyRaw.encode_nat,
        BinaryNatEncoding.length_encodeNat]
    have ht : w * (S + n) + 1 ≤ 2 ^ (w.size + S.size + n.size) := by
      rw [pow_add, pow_add]
      have e : (w + 1) * ((S + 1) * (n + 1)) = w * (S + n) + 1 + (w * S * n + w + S * n + S + n) :=
        by ring
      calc w * (S + n) + 1 ≤ (w + 1) * ((S + 1) * (n + 1)) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ 2 ^ w.size * (2 ^ S.size * 2 ^ n.size) :=
          Nat.mul_le_mul hw (Nat.mul_le_mul hS hn)
        _ = 2 ^ w.size * 2 ^ S.size * 2 ^ n.size := by ring
    have he : w.size + S.size + n.size ≤ 2 * (bitEncode (((μ, n, w), S) :
        (ℕ × ℕ × ℕ) × ℕ)).length + 1 := by omega
    have hl : (bitEncode (((μ, n, w), S) :: l)).length =
        2 * (bitEncode (((μ, n, w), S) : (ℕ × ℕ × ℕ) × ℕ)).length + 1 +
          (bitEncode l).length := by
      rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    have hpow := Nat.pow_le_pow_right (show 0 < 2 by norm_num) he
    calc cost c (((μ, n, w), S) :: l) + 1 = cost (c + w * (S + n)) l + 1 := rfl
      _ ≤ (c + w * (S + n) + 1) * 2 ^ (bitEncode l).length := h
      _ ≤ (c + 1) * (w * (S + n) + 1) * 2 ^ (bitEncode l).length := by
        refine Nat.mul_le_mul_right _ ?_
        have e : (c + 1) * (w * (S + n) + 1) = c * (w * (S + n)) + c + w * (S + n) + 1 := by ring
        omega
      _ ≤ (c + 1) * 2 ^ (2 * (bitEncode (((μ, n, w), S) : (ℕ × ℕ × ℕ) × ℕ)).length + 1) *
          2 ^ (bitEncode l).length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ht.trans hpow))
      _ = (c + 1) * 2 ^ (bitEncode (((μ, n, w), S) :: l)).length := by
        rw [hl, pow_add, pow_add]; ring

private theorem polyCost :
    PolyRaw (fun p : ℕ × List ((ℕ × ℕ × ℕ) × ℕ) => cost p.1 p.2) := by
  have hf : PolyRaw (fun p : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => p.1 + p.2.1.2.2 * (p.2.2 + p.2.1.2.1)) :=
    PolyRaw.natAdd PolyRaw.fst (PolyRaw.natMul
      (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd) PolyRaw.snd)
      (PolyRaw.natAdd (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
        (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd)
          PolyRaw.fst)))
  refine PolyRaw.foldl hf Polynomial.X fun c l => ?_
  have h := cost_succ_le c l
  have hc := Nat.lt_size_self c
  have hlt : cost c l < 2 ^ (c.size + (bitEncode l).length) := by
    rw [pow_add]
    calc cost c l < (c + 1) * 2 ^ (bitEncode l).length := by omega
      _ ≤ 2 ^ c.size * 2 ^ (bitEncode l).length := Nat.mul_le_mul_right _ hc
  have hs := Nat.size_le.mpr hlt
  simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
    PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat]
  exact hs.trans (by omega)

private theorem polyCheck : PolyRaw check := by
  have hJ : PolyRaw (fun q : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ =>
      q.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hZ : PolyRaw (fun q : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ =>
      q.1.1.zip q.2) := PolyRaw.comp (PolyRaw.pair hJ PolyRaw.snd) PolyRaw.zip
  have hL := PolyRaw.comp hZ PolyRaw.zipIdx
  -- well-formed jobs
  have hjob : PolyRaw (fun p : (TwoMachineUnitNoWaitJobShopWeightedCompletionInstance ×
      List ℕ) × (ℕ × ℕ × ℕ) => (decide (p.2.1 = 1) || decide (p.2.1 = 2)) &&
        decide (0 < p.2.2.1)) :=
    PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· || ·)
      (PolyRaw.decide_eq (PolyRaw.comp PolyRaw.snd PolyRaw.fst) (PolyRaw.const 1))
      (PolyRaw.decide_eq (PolyRaw.comp PolyRaw.snd PolyRaw.fst) (PolyRaw.const 2)))
      (PolyRaw.decide_lt (PolyRaw.const 0)
        (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst))
  have hwf := PolyRaw.comp (PolyRaw.listMap (f := fun _ job => (decide (job.1 = 1) ||
    decide (job.1 = 2)) && decide (0 < job.2.1)) hJ hjob) polyAllTrue
  have hlen := PolyRaw.decide_eq (PolyRaw.comp PolyRaw.snd PolyRaw.length)
    (PolyRaw.comp hJ PolyRaw.length)
  -- pairs of jobs
  have hapart : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => apart r.1 r.2) := by
    have a2 : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.1.2) :=
      PolyRaw.comp PolyRaw.fst PolyRaw.snd
    have b2 : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.2.2) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have an : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.1.1.2.1) :=
      PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) PolyRaw.fst
    have bn : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.2.1.2.1) :=
      PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd) PolyRaw.fst
    have aμ : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.1.1.1) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst
    have bμ : PolyRaw (fun r : ((ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => r.2.1.1) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    exact PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
      (PolyRaw.not_comp (PolyRaw.decide_lt b2 (PolyRaw.natAdd a2 an)))
      (PolyRaw.not_comp (PolyRaw.decide_lt a2 (PolyRaw.natAdd b2 bn))))
      (PolyRaw.not_comp (PolyRaw.decide_eq
        (PolyRaw.comp (g := fun p : ℕ × ℕ => p.1 % p.2)
          (PolyRaw.pair (PolyRaw.natAdd aμ a2) (PolyRaw.const 2)) BinaryNatArith.natMod_raw)
        (PolyRaw.comp (g := fun p : ℕ × ℕ => p.1 % p.2)
          (PolyRaw.pair (PolyRaw.natAdd bμ b2) (PolyRaw.const 2)) BinaryNatArith.natMod_raw)))
  have hinner : PolyRaw (fun r : ((TwoMachineUnitNoWaitJobShopWeightedCompletionInstance ×
      List ℕ) × (((ℕ × ℕ × ℕ) × ℕ) × ℕ)) × (((ℕ × ℕ × ℕ) × ℕ) × ℕ) =>
        decide (r.1.2.2 = r.2.2) || apart r.1.2.1 r.2.1) :=
    PolyRaw.boolOp (· || ·)
      (PolyRaw.decide_eq (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
        (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
        PolyRaw.fst) (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) hapart)
  have hrow := PolyRaw.listMap (h := fun p : (TwoMachineUnitNoWaitJobShopWeightedCompletionInstance
      × List ℕ) × (((ℕ × ℕ × ℕ) × ℕ) × ℕ) => (p.1.1.1.zip p.1.2).zipIdx)
    (f := fun p b => decide (p.2.2 = b.2) || apart p.2.1 b.1) (PolyRaw.comp PolyRaw.fst hL) hinner
  have hpairs := PolyRaw.comp (PolyRaw.listFlatMap (f := fun q a => ((q.1.1.zip q.2).zipIdx).map
    fun b => decide (a.2 = b.2) || apart a.1 b.1) hL hrow) polyAllTrue
  -- the bound
  have hcost := PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hZ) polyCost
  have hfin := PolyRaw.not_comp (PolyRaw.decide_lt (PolyRaw.comp PolyRaw.fst PolyRaw.snd) hcost)
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hwf hlen)
    hpairs) hfin

private theorem polyVerify : IsPolyTime verify := by
  have hc : PolyCanonical (TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ) :=
    polyCanonical_prod (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
      polyCanonical_nat) (polyCanonical_list polyCanonical_nat)
  have hn := polyDecodable_nat
  have hd : PolyDecodable (TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ) :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn
      (polyDecodable_prod hn hn))) hn) (polyDecodable_list hn)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hr : IsPolyTime fun s : List Bool =>
      delimit (StreamScan.unframeBits (firstFrame s)) ++ StreamScan.unframeBits (afterFrame s) :=
    polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (hr.comp (PolyRaw.decodeElim hc hd polyCheck false)) fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### The check on decoded data -/

section Decoded

variable {i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance}

private theorem allTrue_iff (l : List Bool) : allTrue l = true ↔ ∀ b ∈ l, b = true := by
  suffices h : ∀ acc, l.foldl (fun x y => x && y) acc = (acc && l.all id) by
    simp [allTrue, h]
  induction l with
  | nil => simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.all_cons, id, Bool.and_assoc]

private theorem cost_eq (c : ℕ) (l : List ((ℕ × ℕ × ℕ) × ℕ)) :
    cost c l = c + (l.map fun p => p.1.2.2 * (p.2 + p.1.2.1)).sum := by
  induction l generalizing c with
  | nil => simp [cost]
  | cons p l ih =>
    change cost (c + p.1.2.2 * (p.2 + p.1.2.1)) l = _
    rw [ih, List.map_cons, List.sum_cons]
    ring

-- The total weighted completion time as a sum over the jobs.
private theorem cost_zip {c : List ℕ} (hl : c.length = i.1.length) :
    cost 0 (i.1.zip c) = ∑ j : Fin i.1.length,
      (i.1.get j).2.2 * (c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1) := by
  rw [cost_eq, zero_add, ← Fin.sum_univ_fun_getElem]
  have hz : (i.1.zip c).length = i.1.length := by simp [hl]
  refine Fintype.sum_equiv (finCongr hz) _ _ fun j => ?_
  simp [List.getElem_zip]

private theorem mem_zipIdx_zip {c : List ℕ} (hl : c.length = i.1.length) (j : Fin i.1.length) :
    ((i.1.get j, c[j.1]'(j.2.trans_eq hl.symm)), j.1) ∈ (i.1.zip c).zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getElem?_zip_eq_some]

private theorem of_mem_zipIdx_zip {c : List ℕ} (hl : c.length = i.1.length)
    {a : ((ℕ × ℕ × ℕ) × ℕ) × ℕ} (ha : a ∈ (i.1.zip c).zipIdx) :
    ∃ j : Fin i.1.length, a = ((i.1.get j, c[j.1]'(j.2.trans_eq hl.symm)), j.1) := by
  rw [List.mem_zipIdx_iff_getElem?] at ha
  have hlt : a.2 < i.1.length := by
    by_contra h
    rw [List.getElem?_eq_none (by simp [hl]; omega)] at ha
    cases ha
  refine ⟨⟨a.2, hlt⟩, ?_⟩
  rw [List.getElem?_eq_getElem (by simp [hl]; omega), Option.some.injEq,
    List.getElem_zip] at ha
  obtain ⟨a1, a2⟩ := a
  simp only at ha hlt ⊢
  rw [← ha]
  rfl

private theorem wf_iff :
    allTrue (i.1.map fun job => (decide (job.1 = 1) || decide (job.1 = 2)) &&
      decide (0 < job.2.1)) = true ↔ WellFormed i := by
  simp only [allTrue_iff, List.forall_mem_map, WellFormed, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]

private theorem pairs_iff (L : List (((ℕ × ℕ × ℕ) × ℕ) × ℕ)) :
    allTrue (L.flatMap fun a => L.map fun b => decide (a.2 = b.2) || apart a.1 b.1) = true ↔
      ∀ a ∈ L, ∀ b ∈ L, a.2 = b.2 ∨ apart a.1 b.1 = true := by
  rw [allTrue_iff]
  simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h a ha b hb
    simpa using h _ a ha b hb rfl
  · rintro h _ a ha b hb rfl
    simpa using h a ha b hb

private theorem check_iff (c : List ℕ) :
    check (i, c) = true ↔ WellFormed i ∧ ∃ hl : c.length = i.1.length,
      (∀ j j' : Fin i.1.length, j ≠ j' → apart (i.1.get j, c[j.1]'(j.2.trans_eq hl.symm))
        (i.1.get j', c[j'.1]'(j'.2.trans_eq hl.symm)) = true) ∧
      ∑ j : Fin i.1.length,
        (i.1.get j).2.2 * (c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1) ≤ i.2 := by
  simp only [check, Bool.and_eq_true, wf_iff, pairs_iff, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨⟨⟨hw, hl⟩, hp⟩, hk⟩
    refine ⟨hw, hl, fun j j' hne => ?_, (cost_zip hl).symm ▸ hk⟩
    rcases hp _ (mem_zipIdx_zip hl j) _ (mem_zipIdx_zip hl j') with h | h
    · exact absurd (Fin.ext h) hne
    · exact h
  · rintro ⟨hw, hl, hp, hk⟩
    refine ⟨⟨⟨hw, hl⟩, fun a ha a' ha' => ?_⟩, (cost_zip hl) ▸ hk⟩
    obtain ⟨j, rfl⟩ := of_mem_zipIdx_zip hl ha
    obtain ⟨j', rfl⟩ := of_mem_zipIdx_zip hl ha'
    by_cases hj : j = j'
    · exact Or.inl (congrArg Fin.val hj)
    · exact Or.inr (hp j j' hj)

private theorem sound {c : List ℕ} (hc : check (i, c) = true) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i := by
  obtain ⟨hw, hl, hp, hk⟩ := (check_iff c).mp hc
  refine ⟨hw, fun o => c[o.1.1]'(o.1.2.trans_eq hl.symm) + o.2.1, fun o o' hne hm => ?_,
    fun j k k' hk' => by simp only; omega, fun j => c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1,
    fun j k hk' => by simp only; omega, hk⟩
  obtain ⟨j, k⟩ := o
  obtain ⟨j', k'⟩ := o'
  have hk := k.2
  have hk' := k'.2
  simp only
  by_cases hj : j = j'
  · subst hj
    have : k.1 ≠ k'.1 := fun h => hne (by rw [Fin.ext h])
    omega
  · have h := hp j j' hj
    have hμ := (hw _ (List.get_mem i.1 j)).1
    have hμ' := (hw _ (List.get_mem i.1 j')).1
    simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    unfold machine at hm
    simp only at hm
    split_ifs at hm <;> omega

-- Two distinct jobs of a feasible schedule never use the same machine at the same time.
private theorem apart_of_feasible {σ : Operation i → ℕ} (hw : WellFormed i)
    (h1 : ∀ o o', o ≠ o' → machine i o = machine i o' → σ o + 1 ≤ σ o' ∨ σ o' + 1 ≤ σ o)
    {S : Fin i.1.length → ℕ} (hσ : ∀ j (k : Fin (i.1.get j).2.1), σ ⟨j, k⟩ = S j + k.1)
    {j j' : Fin i.1.length} (hne : j ≠ j') : apart (i.1.get j, S j) (i.1.get j', S j') = true := by
  by_contra hna
  simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    not_or, not_le] at hna
  obtain ⟨⟨ha, hb⟩, hpar⟩ := hna
  have hμ := hw _ (List.get_mem i.1 j)
  have hμ' := hw _ (List.get_mem i.1 j')
  -- a common time of the two jobs
  obtain ⟨t, ht⟩ : ∃ t, S j ≤ t ∧ S j' ≤ t ∧ t < S j + (i.1.get j).2.1 ∧
      t < S j' + (i.1.get j').2.1 :=
    ⟨if S j ≤ S j' then S j' else S j, by split_ifs <;> omega⟩
  let o : Operation i := ⟨j, ⟨t - S j, by omega⟩⟩
  let o' : Operation i := ⟨j', ⟨t - S j', by omega⟩⟩
  have hm : machine i o = machine i o' := by
    unfold machine
    simp only [o, o']
    split_ifs <;> omega
  have h := h1 o o' (fun h => hne (congrArg Sigma.fst h)) hm
  rw [hσ, hσ] at h
  simp only at h
  omega

-- A feasible schedule within the bound gives start times that pass the check, all at most `K`
-- plus the total number of operations: the jobs of weight `0` are moved after `K`, one after
-- another.
private theorem complete (hw : WellFormed i)
    (hf : TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i) :
    ∃ c : List ℕ, check (i, c) = true ∧
      ∀ s ∈ c, s ≤ i.2 + ∑ l : Fin i.1.length, (i.1.get l).2.1 := by
  obtain ⟨σ, h1, h2, C, h3, hsum⟩ := hf
  have hpos (j : Fin i.1.length) : 0 < (i.1.get j).2.1 := (hw _ (List.get_mem i.1 j)).2
  let S : Fin i.1.length → ℕ := fun j => σ ⟨j, ⟨0, hpos j⟩⟩
  have hσ (j : Fin i.1.length) (k : Fin (i.1.get j).2.1) : σ ⟨j, k⟩ = S j + k.1 := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [h2 j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
      rfl
  have hC (j : Fin i.1.length) : C j = S j + (i.1.get j).2.1 := by
    have hj := hpos j
    rw [h3 j ⟨(i.1.get j).2.1 - 1, by omega⟩ (by simp only; omega), hσ]
    simp only
    omega
  have hle (j : Fin i.1.length) (hj : 0 < (i.1.get j).2.2) :
      S j + (i.1.get j).2.1 ≤ i.2 := by
    rw [← hC]
    calc C j ≤ (i.1.get j).2.2 * C j := Nat.le_mul_of_pos_left _ hj
      _ ≤ ∑ j, (i.1.get j).2.2 * C j :=
        Finset.single_le_sum (f := fun j => (i.1.get j).2.2 * C j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ i.2 := hsum
  -- the operations of the weight-`0` jobs before `j`
  let P : Fin i.1.length → ℕ := fun j => ∑ l : Fin i.1.length,
    if l < j ∧ (i.1.get l).2.2 = 0 then (i.1.get l).2.1 else 0
  have hP (j : Fin i.1.length) : P j ≤ ∑ l : Fin i.1.length, (i.1.get l).2.1 :=
    Finset.sum_le_sum fun l _ => by split_ifs <;> omega
  have hPlt {j j' : Fin i.1.length} (hjj : j < j') (hz : (i.1.get j).2.2 = 0) :
      P j + (i.1.get j).2.1 ≤ P j' := by
    have e : P j + (i.1.get j).2.1 = ∑ l : Fin i.1.length,
        ((if l < j ∧ (i.1.get l).2.2 = 0 then (i.1.get l).2.1 else 0) +
          if l = j then (i.1.get l).2.1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [P]
    rw [e]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : l = j
    · subst hl
      have h1 : ¬ (l < l ∧ (i.1.get l).2.2 = 0) := fun h => lt_irrefl l h.1
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left ⟨hjj, hz⟩, zero_add]
    · rw [ite_eq_right hl, add_zero]
      by_cases h : l < j ∧ (i.1.get l).2.2 = 0
      · rw [ite_eq_left h, ite_eq_left ⟨h.1.trans hjj, h.2⟩]
      · rw [ite_eq_right h]
        exact Nat.zero_le _
  let S' : Fin i.1.length → ℕ := fun j => if 0 < (i.1.get j).2.2 then S j else i.2 + P j
  refine ⟨List.ofFn S', (check_iff _).mpr ⟨hw, by simp, fun j j' hne => ?_, ?_⟩, ?_⟩
  · simp only [List.getElem_ofFn, Fin.eta]
    have happ := apart_of_feasible hw h1 hσ hne
    have hl := hle j
    have hl' := hle j'
    simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at happ ⊢
    by_cases hw1 : 0 < (i.1.get j).2.2 <;> by_cases hw2 : 0 < (i.1.get j').2.2
    · simp only [S', ite_eq_left hw1, ite_eq_left hw2]
      exact happ
    · simp only [S', ite_eq_left hw1, ite_eq_right hw2]
      have := hl hw1
      omega
    · simp only [S', ite_eq_right hw1, ite_eq_left hw2]
      have := hl' hw2
      omega
    · simp only [S', ite_eq_right hw1, ite_eq_right hw2]
      rcases lt_or_gt_of_ne hne with hjj | hjj
      · have := hPlt hjj (by omega)
        omega
      · have := hPlt hjj (by omega)
        omega
  · simp only [List.getElem_ofFn, Fin.eta]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsum
    rw [hC]
    by_cases hj : 0 < (i.1.get j).2.2
    · simp only [S', ite_eq_left hj]
    · simp only [S', ite_eq_right hj, Nat.eq_zero_of_not_pos hj, zero_mul]
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    simp only [S']
    split_ifs with hj
    · have := hle j hj
      omega
    · have := hP j
      omega

end Decoded

/-! ### A short certificate -/

-- The sum of a list of naturals is below `2` to the sum of their binary sizes.
private theorem sum_lt_two_pow (l : List ℕ) : l.sum < 2 ^ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := Nat.lt_size_self a
    rw [List.sum_cons, List.map_cons, List.sum_cons, pow_add]
    have e : (a + 1) * (l.sum + 1) = a * l.sum + a + l.sum + 1 := by ring
    calc a + l.sum < (a + 1) * (l.sum + 1) := by omega
      _ ≤ 2 ^ a.size * 2 ^ (l.map Nat.size).sum := Nat.mul_le_mul ha ih

private theorem input_bounds {x : List Bool}
    {i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2 < 2 ^ (x.length + 1) ∧
      ∑ l : Fin i.1.length, (i.1.get l).2.1 < 2 ^ x.length := by
  obtain ⟨jobs, K⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  have hlen := decoded_list_length_le hp
  have hsz := sum_le_of_decode (fun job : ℕ × ℕ × ℕ => job.2.1.size) (fun b job hb => by
    obtain ⟨q, r', rfl, -, hr'⟩ := decoded_pair_parts hb
    obtain ⟨q', r'', rfl, hq', -⟩ := decoded_pair_parts hr'
    have := size_decodeNat_le q'
    rw [decodeNat_eq_of_decode hq'] at this
    simp only [List.length_append, length_delimit]
    exact this.trans (by omega)) hp
  have hK := size_decodeNat_le r
  rw [decodeNat_eq_of_decode hr] at hK
  have hN : (jobs.map fun job => job.2.1).sum < 2 ^ (jobs.map fun job => job.2.1.size).sum := by
    have h := sum_lt_two_pow (jobs.map fun job => job.2.1)
    rwa [List.map_map] at h
  have hsum : ∑ l : Fin jobs.length, (jobs.get l).2.1 = (jobs.map fun job => job.2.1).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_, ?_⟩
  · calc K < 2 ^ K.size := Nat.lt_size_self K
      _ ≤ 2 ^ (2 * p.length + 1 + r.length + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hsum]
    exact hN.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

-- The verifier decodes the pair of an instance and a certificate exactly when both decode.
private theorem decode_pair_some {x w : List Bool}
    {i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance} {c : List ℕ}
    (hx : bitDecode x = some i) (hc : bitDecode w = some c) :
    bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ)
      (delimit x ++ w) = some (i, c) := by
  have h := decode_pair_isSome (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance)
    (β := List ℕ) (delimit x ++ w)
  rw [undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hx, hc] at h
  obtain ⟨⟨a, b⟩, hp⟩ := Option.isSome_iff_exists.mp (by simpa using h)
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  rw [firstFrame_delimit, hx, Option.some.injEq] at ha
  rw [afterFrame_delimit, hc, Option.some.injEq] at hb
  rw [hp, ha, hb]

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP :
    twoMachineUnitNoWaitJobShopWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  -- an accepted certificate decodes, together with the instance
  have hacc (w : List Bool) (h : verify (x, w) = true) : ∃ i c,
      bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) x = some i ∧
        bitDecode (α := List ℕ) w = some c ∧ check (i, c) = true := by
    cases hp : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ)
        (delimit x ++ w) with
    | none => simp [verify, hp] at h
    | some q =>
      obtain ⟨ha, hb⟩ := decode_pair_fields hp
      rw [firstFrame_delimit] at ha
      rw [afterFrame_delimit] at hb
      simp only [verify, hp, Option.elim_some] at h
      exact ⟨q.1, q.2, ha, hb, h⟩
  cases hx : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) x with
  | none =>
    simp only [twoMachineUnitNoWaitJobShopWeightedCompletionDec, hx, Bool.false_eq_true,
      false_iff, not_exists, not_and]
    intro w _ h
    obtain ⟨i, c, hi, -, -⟩ := hacc w h
    rw [hx] at hi
    cases hi
  | some i =>
    simp only [twoMachineUnitNoWaitJobShopWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := complete hw hf
      obtain ⟨hn, hK, hN⟩ := input_bounds hx
      refine ⟨bitEncode c, ?_, ?_⟩
      · have hc' : c.length = i.1.length := ((check_iff c).mp hc).2.1
        have hsize : ∀ s ∈ c, s.size ≤ x.length + 2 := fun s h => Nat.size_le.mpr (by
          have := hs s h
          calc s < 2 ^ (x.length + 1) + 2 ^ x.length := by omega
            _ ≤ 2 ^ (x.length + 2) := by rw [pow_succ, pow_succ, pow_succ]; omega)
        have hl := list_nat_encode_length_le c (x.length + 2) hsize
        rw [hc'] at hl
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, decode_pair_some hx (bitDecode_bitEncode c), Option.elim_some]
        exact hc
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, hi, -, hc⟩ := hacc w h
      rw [hx, Option.some.injEq] at hi
      subst hi
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion
