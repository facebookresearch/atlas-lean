/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Two-machine unit-time no-wait job shop: NP membership for weighted tardiness

The certificate lists the jobs in order, each with the start time of its first operation. The
verifier never enumerates the operations of a job. The first machine and the start time determine
which of two alternating tracks a job uses, so only intervals on the same track must be disjoint.

In a schedule within budget, each positive-weight job finishes by its due date plus the budget.
Zero-weight jobs can be moved to disjoint blocks after that horizon. So every yes-instance has an
accepted certificate in which each start time has at most `2 * N + 1` bits, where `N` is the length
of the encoded instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Certificate format and test -/

private abbrev Inst := TwoMachineUnitNoWaitJobShopWeightedTardinessInstance

-- A job `(μ, n, d, w)` and the start time of its first operation.
private abbrev Row := (ℕ × ℕ × ℕ × ℕ) × ℕ

-- One job finishes before the other starts, or the two jobs are on different tracks.
private def apart (a b : Row) : Bool :=
  decide (a.2 + a.1.2.1 ≤ b.2) || decide (b.2 + b.1.2.1 ≤ a.2) ||
    !decide ((a.1.1 + a.2) % 2 = (b.1.1 + b.2) % 2)

private theorem apart_iff (j k : ℕ × ℕ × ℕ × ℕ) (s t : ℕ) : apart (j, s) (k, t) = true ↔
    s + j.2.1 ≤ t ∨ t + k.2.1 ≤ s ∨ (j.1 + s) % 2 ≠ (k.1 + t) % 2 := by
  simp [apart, or_assoc]

-- The weighted tardiness of a job.
private def cost (a : Row) : ℕ := a.1.2.2.2 * (a.2 + a.1.2.1 - a.1.2.2.1)

-- The rows list the jobs in order, the instance is well formed, every two rows are apart, and the
-- total cost is within budget.
private def check (z : Inst × List Row) : Bool :=
  decide (z.2.map Prod.fst = z.1.1) &&
    (z.1.1.all fun j => (decide (j.1 = 1) || decide (j.1 = 2)) && decide (0 < j.2.1)) &&
    decide (z.2.Pairwise fun a b => apart a b = true) &&
    decide ((z.2.map cost).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.listSum BinaryNatGcd.le2 BinaryNatGcd.mod2 in
private theorem polyRaw_check : PolyRaw check := by
  have h : PolyRaw fun z : Inst × List Row => decide (z.2.Pairwise fun a b => apart a b = true) :=
    PolyRaw.listPairwise (R := fun _ => apart) PolyRaw.snd (by unfold apart; fun_prop)
  unfold check cost
  fun_prop

/-! ### The two tracks of the job shop -/

-- The instance is well formed, and when job `j` starts at time `s j`, every two jobs are apart and
-- the total cost is within budget.
private def Plan (i : Inst) (s : Fin i.1.length → ℕ) : Prop :=
  WellFormed i ∧ (∀ j k, j < k → apart (i.1.get j, s j) (i.1.get k, s k) = true) ∧
    ∑ j, cost (i.1.get j, s j) ≤ i.2

private theorem check_ofFn (i : Inst) (s : Fin i.1.length → ℕ) :
    check (i, List.ofFn fun j => (i.1.get j, s j)) = true ↔ Plan i s := by
  simp [check, Plan, WellFormed, List.pairwise_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, and_assoc]

private theorem machine_eq_iff {i : Inst} (hw : WellFormed i) (o p : Operation i) :
    machine i o = machine i p ↔
      ((i.1.get o.1).1 + o.2.val) % 2 = ((i.1.get p.1).1 + p.2.val) % 2 := by
  have ho := (hw _ (i.1.get_mem o.1)).1
  have hp := (hw _ (i.1.get_mem p.1)).1
  unfold machine
  split_ifs <;> omega

private theorem realize {i : Inst} {s : Fin i.1.length → ℕ} (h : Plan i s) :
    TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  obtain ⟨hw, hd, hk⟩ := h
  refine ⟨fun o => s o.1 + o.2.val, ?_, fun j a b hb => ?_, fun j => s j + (i.1.get j).2.1,
    fun j a ha => ?_, hk⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hne hm
    rw [machine_eq_iff hw] at hm
    dsimp only at hm ⊢
    by_contra ht
    rcases lt_trichotomy j k with h | rfl | h
    · have := (apart_iff ..).mp (hd j k h)
      omega
    · exact hne (by rw [show a = b from Fin.ext (by omega)])
    · have := (apart_iff ..).mp (hd k j h)
      omega
  · dsimp only
    omega
  · dsimp only
    omega

private theorem sound {i : Inst} {c : List Row} (h : check (i, c) = true) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  have hc : c.map Prod.fst = i.1 := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  have hl : c.length = i.1.length := by rw [← hc, List.length_map]
  have he : c = List.ofFn fun j : Fin i.1.length => (i.1.get j, (c[j.val]'(by omega)).2) := by
    refine List.ext_getElem (by simp [hl]) fun j _ _ => ?_
    simp [← hc]
  rw [he, check_ofFn] at h
  exact ⟨h.1, realize h⟩

/-! ### Bounding the schedule without expanding operation counts -/

-- A well-formed feasible instance with at most `N` jobs, and with its budget, operation counts and
-- due dates below `2 ^ N`, has a plan with start times below `2 ^ (2 * N + 1)`. Job `j` of weight
-- zero gets its own block numbered `j + 1`, beyond all positive-weight jobs.
private theorem extract {i : Inst} {N : ℕ} (hl : i.1.length ≤ N) (hK : i.2 < 2 ^ N)
    (hi : ∀ j ∈ i.1, j.2.1 < 2 ^ N ∧ j.2.2.1 < 2 ^ N) (hw : WellFormed i)
    (h : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) :
    ∃ s, Plan i s ∧ ∀ j, s j < 2 ^ (2 * N + 1) := by
  obtain ⟨σ, hd, hn, C, hc, hk⟩ := h
  have hw' := fun j => hw _ (i.1.get_mem j)
  have hi' := fun j => hi _ (i.1.get_mem j)
  let S := fun j => σ ⟨j, ⟨0, (hw' j).2⟩⟩
  have atTime (j) (a : Fin (i.1.get j).2.1) : σ ⟨j, a⟩ = S j + a.val := by
    obtain ⟨a, ha⟩ := a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [hn j ⟨a, by omega⟩ _ rfl, ih]
      rfl
  have hC (j) : C j = S j + (i.1.get j).2.1 := by
    have hp := (hw' j).2
    rw [hc j ⟨_, Nat.sub_one_lt hp.ne'⟩ (Nat.sub_add_cancel hp), atTime, Nat.add_assoc,
      Nat.sub_add_cancel hp]
  let B := 2 ^ (N + 1)
  have hB : B = 2 ^ N * 2 := pow_succ _ _
  have finish (j) (h : (i.1.get j).2.2.2 ≠ 0) : S j + (i.1.get j).2.1 ≤ B := by
    have ht := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hk)
    have := (hi' j).2
    have := hC j
    omega
  have late (j : Fin i.1.length) : B ≤ (j.val + 1) * B := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨fun j => if (i.1.get j).2.2.2 = 0 then (j.val + 1) * B else S j,
    ⟨hw, fun j k hjk => ?_, ?_⟩, fun j => ?_⟩
  · rw [apart_iff]
    dsimp only
    split_ifs with hj hk
    · have := Nat.mul_le_mul_right B (show j.val + 1 + 1 ≤ k.val + 1 by omega)
      rw [Nat.succ_mul] at this
      have := (hi' j).1
      omega
    · exact .inr (.inl ((finish k hk).trans (late j)))
    · exact .inl ((finish j hj).trans (late k))
    · by_contra! hover
      let t := max (S j) (S k)
      let a : Fin (i.1.get j).2.1 := ⟨t - S j, by have := (hw' j).2; omega⟩
      let b : Fin (i.1.get k).2.1 := ⟨t - S k, by have := (hw' k).2; omega⟩
      have hh := hd ⟨j, a⟩ ⟨k, b⟩ (fun e => hjk.ne (congrArg Sigma.fst e))
        ((machine_eq_iff hw _ _).mpr (by dsimp only [a, b]; omega))
      rw [atTime, atTime] at hh
      dsimp only [a, b] at hh
      omega
  · refine (Finset.sum_le_sum fun j _ => ?_).trans hk
    dsimp only [cost]
    split_ifs with h
    · simp only [h, Nat.zero_mul, le_refl]
    · rw [hC]
  · have hlt : j.val + 1 < 2 ^ N := lt_of_le_of_lt (by omega : _ ≤ N) Nat.lt_two_pow_self
    rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _))
    dsimp only
    split_ifs with h
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans ((finish j h).trans (late j))

/-! ### Membership -/

private theorem complete {i : Inst} (hw : WellFormed i)
    (h : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) :
    ∃ c : List Row, check (i, c) = true ∧
      (bitEncode c).length ≤ (bitEncode i).length * (8 * (bitEncode i).length + 5) := by
  have hf := PolyRaw.length_encode_fst_le i
  have hl := (PolyRaw.length_le_encode_list i.1).trans hf
  have hK := PolyRaw.length_encode_snd_le i
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le] at hK
  obtain ⟨s, hs, hb⟩ := extract hl hK (fun j h => by
    have := PolyRaw.length_encode_mem_le h
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at this
    exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩) hw h
  refine ⟨_, (check_ofFn i s).mpr hs, (PolyRaw.length_encode_list_le _
    (4 * (bitEncode i).length + 2) fun a ha => ?_).trans ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have := PolyRaw.length_encode_mem_le (i.1.get_mem j)
    have := Nat.size_le.mpr (hb j)
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    dsimp only
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hl (by omega)

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED TARDINESS, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopWeightedTardiness_mem_NP :
    twoMachineUnitNoWaitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have cj := polyCanonical_prod polyCanonical_nat <| polyCanonical_prod polyCanonical_nat <|
    polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dj := polyDecodable_prod polyDecodable_nat <| polyDecodable_prod polyDecodable_nat <|
    polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_list cj) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list dj) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod cj polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod dj polyDecodable_nat))
    (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.X * (Polynomial.C 8 * Polynomial.X + Polynomial.C 5))
    fun i h => by simpa using complete h.1 h.2
  cases hx : bitDecode (α := Inst) x <;>
    simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, hx]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
