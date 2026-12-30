/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Unit open shop with symmetric transportation delays belongs to NP

The certificate gives start times and a list of numbers. The list supplies both the indices
for the verifier's loops and witnesses to binary additions. Checking that zero occurs and that
successors occur up to both dimensions prevents omitted checks. The verifier never loops up to
a binary input number: it scans just the supplied lists, even on malformed inputs.

`Reads` and `Tests` track polynomial-time operations on raw frames along with their meaning
on successfully decoded inputs. Thus nested scans can refer to the instance and previously
bound indices without assuming the frames use canonical representations of numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open NoWaitFlowShopScheduling (taskLength)

private abbrev Shop := UnitOpenShopSymmetricTransportationDelaysInstance
private abbrev Certificate := List ℕ × List (List ℕ)

private def cell (s : List (List ℕ)) (j p : ℕ) := (s.getD j []).getD p 0

-- The verifier may use a ragged start table: missing entries mean zero, so the table
-- always denotes a total schedule. The actual input matrices must have the stated shape.
private def shape (i : Shop) : Prop :=
  NoWaitFlowShopScheduling.WellFormed i.1 ∧ (∀ row ∈ i.1.2.1, ∀ t ∈ row, t = 1) ∧
    i.2.length = i.1.1 ∧ ∀ row ∈ i.2, row.length = i.1.1

private def covers (i : Shop) (L : List ℕ) : Prop :=
  (∃ k ∈ L, k = 0) ∧
    (∀ k ∈ L, k < i.1.1 → ∃ u ∈ L, k + 1 = u) ∧
    ∀ k ∈ L, k < i.1.2.1.length → ∃ u ∈ L, k + 1 = u

private def matrix (i : Shop) (L : List ℕ) : Prop :=
  ∀ p ∈ L, p < i.1.1 → cell i.2 p p = 0 ∧
    ∀ q ∈ L, q < i.1.1 → cell i.2 p q = cell i.2 q p

private def times (i : Shop) (L : List ℕ) (s : List (List ℕ)) : Prop :=
  ∀ p ∈ L, p < i.1.1 → ∀ j ∈ L, j < i.1.2.1.length →
    cell s j p < i.1.2.2 ∧
    (∀ k ∈ L, k < i.1.2.1.length → cell s j p = cell s k p → j = k) ∧
    ∀ q ∈ L, q < i.1.1 → p ≠ q → ¬ cell s j q < cell s j p →
      ∃ u ∈ L, cell s j p + cell i.2 p q = u ∧ u < cell s j q

private def accepts (a : Shop × Certificate) : Prop :=
  shape a.1 ∧ covers a.1 a.2.1 ∧ matrix a.1 a.2.1 ∧ times a.1 a.2.1 a.2.2

private theorem checks_accepts : Tests accepts := by
  unfold accepts shape NoWaitFlowShopScheduling.WellFormed covers matrix times cell Ne
  repeat' first
    | apply Tests.both
    | apply Reads.all
    | apply Reads.ex
    | apply Tests.neg
    | apply Tests.imp
    | apply Reads.lenEq
    | apply Reads.ltLen
    | apply Reads.eq
    | apply Reads.lt
    | apply Reads.add
    | apply Reads.getD
    | exact source
    | apply Reads.left
    | apply Reads.right
    | apply fixed

private theorem task_one {i : Shop} (h : shape i) (p : Fin i.1.1) (j : Fin i.1.2.1.length) :
    taskLength i.1 p j = 1 := by
  have hj := i.1.2.1.get_mem j
  have hp : p.val < (i.1.2.1.get j).length := by rw [h.1.2.1 _ hj]; exact p.isLt
  unfold taskLength
  rw [List.getD_eq_getElem _ _ hp]
  exact h.2.1 _ hj _ (List.getElem_mem hp)

private theorem covers.mem {i : Shop} {L : List ℕ} (h : covers i L) (k : ℕ)
    (hk : k < i.1.1 ∨ k < i.1.2.1.length) : k ∈ L := by
  induction k with
  | zero => obtain ⟨_, h₀, rfl⟩ := h.1; exact h₀
  | succ k ih =>
    have hm := ih (by omega)
    have hs : ∃ u ∈ L, k + 1 = u := by
      rcases hk with h₁ | h₂
      · exact h.2.1 k hm (by omega)
      · exact h.2.2 k hm (by omega)
    obtain ⟨_, hu, rfl⟩ := hs
    exact hu

private theorem sound {i : Shop} {c : Certificate} (h : accepts (i, c)) :
    WellFormed i ∧ UnitOpenShopSymmetricTransportationDelaysFeasible i := by
  obtain ⟨hs, hc, hm, ht⟩ := h
  have mp (p : Fin i.1.1) := hc.mem p (.inl p.isLt)
  have mj (j : Fin i.1.2.1.length) := hc.mem j (.inr j.isLt)
  have atTask (p : Fin i.1.1) (j : Fin i.1.2.1.length) :=
    ht p (mp p) p.isLt j (mj j) j.isLt
  let σ := fun (p : Fin i.1.1) (j : Fin i.1.2.1.length) => cell c.2 j p
  have gap (j : Fin i.1.2.1.length) (p q : Fin i.1.1) (hpq : p ≠ q) (hle : σ p j ≤ σ q j) :
      σ p j + taskLength i.1 p j + delay i p q ≤ σ q j := by
    obtain ⟨u, _, he, hu⟩ := (atTask p j).2.2 q (mp q) q.isLt
      (fun e => hpq (Fin.ext e)) (not_lt.mpr hle)
    rw [task_one hs]
    change σ p j + delay i p q = u at he
    change u < σ q j at hu
    omega
  refine ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_, ?_⟩, σ, ⟨?_, ?_, ?_, ?_⟩, gap⟩
  · exact fun p q => (hm p (mp p) p.isLt).2 q (mp q) q.isLt
  · exact fun p => (hm p (mp p) p.isLt).1
  · intro p j k he
    exact Fin.ext ((atTask p j).2.1 k (mj k) k.isLt he)
  · intro p j k hlt
    rw [task_one hs]
    exact hlt
  · intro j p q hpq
    rw [Set.Ico_disjoint_Ico]
    rcases le_total (σ p j) (σ q j) with hle | hle
    · have := gap j p q hpq hle
      omega
    · have := gap j q p hpq.symm hle
      omega
  · intro p j
    rw [task_one hs]
    exact (atTask p j).1

/-! ### Constructing short witnesses -/

-- Sums only matter when strictly below a start time. Clipping at the deadline
-- bounds the witness independently of unused, potentially very large delays.
private def sums (i : Shop) (σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ) : List ℕ :=
  (List.ofFn fun j => (List.ofFn fun p => List.ofFn fun q =>
    min (σ p j + delay i p q) i.1.2.2).flatten).flatten

private def witness (n : ℕ) (i : Shop) (σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ) : Certificate :=
  (List.range (n + 1) ++ sums i σ, List.ofFn fun j => List.ofFn fun p => σ p j)

private theorem input_bounds {x : List Bool} {i : Shop} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1.1 ≤ x.length ∧ i.1.2.1.length ≤ x.length ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨y, t, rfl, hy, ht⟩ := decoded_pair_parts hx
  obtain ⟨m, r, rfl, _, hr⟩ := decoded_pair_parts hy
  obtain ⟨j, d, rfl, hj, hd⟩ := decoded_pair_parts hr
  have hm := decoded_list_length_le ht
  rw [hw.2.2.1] at hm
  have hn := decoded_list_length_le hj
  have hs := size_decodeNat_le d
  rw [Option.some.inj hd] at hs
  simp only [List.length_append, length_delimit]
  exact ⟨hm.trans (by omega), hn.trans (by omega), hs.trans (by omega)⟩

private theorem complete {x : List Bool} {i : Shop} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ}
    (hs : NoWaitFlowShopScheduling.IsOpenShopSchedule i.1 σ)
    (hd : ∀ j p q, p ≠ q → σ p j ≤ σ q j → σ p j + taskLength i.1 p j + delay i p q ≤ σ q j) :
    accepts (i, witness x.length i σ) := by
  obtain ⟨hm, hn, _⟩ := input_bounds hx hw
  have hshape : shape i := ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
  have mem (k : ℕ) (hk : k ≤ x.length) : k ∈ (witness x.length i σ).1 :=
    List.mem_append_left _ (List.mem_range.mpr (by omega))
  have lookup (j : ℕ) (hj : j < i.1.2.1.length) (p : ℕ) (hp : p < i.1.1) :
      cell (witness x.length i σ).2 j p = σ ⟨p, hp⟩ ⟨j, hj⟩ := by
    simp [cell, witness, hj, hp]
  refine ⟨hshape, ⟨⟨0, mem 0 (by omega), rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact fun k _ hk => ⟨k + 1, mem _ (Nat.le_trans hk hm), rfl⟩
  · exact fun k _ hk => ⟨k + 1, mem _ (Nat.le_trans hk hn), rfl⟩
  · intro p _ hp
    exact ⟨hw.2.2.2.2.2 ⟨p, hp⟩, fun q _ hq => hw.2.2.2.2.1 ⟨p, hp⟩ ⟨q, hq⟩⟩
  · intro p _ hp j _ hj
    dsimp only
    rw [lookup j hj p hp]
    refine ⟨?_, ?_, ?_⟩
    · have h := hs.2.2.2 ⟨p, hp⟩ ⟨j, hj⟩
      rw [task_one hshape] at h
      exact h
    · intro k _ hk he
      rw [lookup k hk p hp] at he
      exact congrArg Fin.val (hs.1 _ he)
    · intro q _ hq hpq hle
      rw [lookup j hj q hq] at hle ⊢
      have hg := hd ⟨j, hj⟩ ⟨p, hp⟩ ⟨q, hq⟩ (fun e => hpq (congrArg Fin.val e))
        (le_of_not_gt hle)
      rw [task_one hshape] at hg
      have hD := hs.2.2.2 ⟨q, hq⟩ ⟨j, hj⟩
      let u := σ ⟨p, hp⟩ ⟨j, hj⟩ + delay i ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨u, List.mem_append_right _ ?_, rfl, by unfold u; omega⟩
      unfold sums
      simp only [List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]
      exact ⟨⟨j, hj⟩, ⟨p, hp⟩, ⟨q, hq⟩, min_eq_left (by omega)⟩

private noncomputable def budget : Polynomial ℕ :=
  let n := Polynomial.X
  let b := 2 * (n + 1) + 1
  2 * ((n + 1 + n * (n * n)) * b) + 1 + n * (2 * (n * b) + 1)

private theorem short {x : List Bool} {i : Shop} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ}
    (hs : NoWaitFlowShopScheduling.IsOpenShopSchedule i.1 σ) :
    (bitEncode (witness x.length i σ)).length ≤ budget.eval x.length := by
  obtain ⟨hm, hn, hD⟩ := input_bounds hx hw
  let n := x.length
  let L := (witness n i σ).1
  let s := (witness n i σ).2
  have hL : L.length ≤ n + 1 + n * (n * n) := by
    have hlen : (sums i σ).length = i.1.2.1.length * (i.1.1 * i.1.1) := by
      simp only [sums, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
        List.ofFn_const, List.sum_replicate_nat]
    simp only [L, witness, List.length_append, List.length_range, hlen]
    exact Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.mul_le_mul hm hm)) _
  have hbits : (bitEncode L).length ≤ (n + 1 + n * (n * n)) * (2 * (n + 1) + 1) := by
    refine (list_nat_encode_length_le L (n + 1) ?_).trans (Nat.mul_le_mul_right _ hL)
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (size_le_self a).trans (List.mem_range.mp ha).le
    · simp only [sums, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and] at ha
      obtain ⟨j, p, q, rfl⟩ := ha
      exact (Nat.size_le_size (min_le_right _ _)).trans hD
  have hrows : (bitEncode s).length ≤ n * (2 * (n * (2 * (n + 1) + 1)) + 1) := by
    refine (length_bitEncode_list_le (l := s) (m := n * (2 * (n + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [s, witness] using hn))
    intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine (list_nat_encode_length_le _ (n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hm))
    intro t ht
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
    exact (Nat.size_le_size (Nat.le_of_add_right_le (hs.2.2.2 p j))).trans hD
  change (delimit (bitEncode L) ++ bitEncode s).length ≤ _
  simp only [List.length_append, length_delimit, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbits) _) hrows

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopSymmetricTransportationDelays_mem_NP :
    unitOpenShopSymmetricTransportationDelaysDec ∈ Cslib.Complexity.NP := by
  classical
  have rows := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable Shop := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod rows polyDecodable_nat)) rows
  have hc := polyDecodable_prod (polyDecodable_list polyDecodable_nat) rows
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ UnitOpenShopSymmetricTransportationDelaysFeasible i)
    (check := fun i c => accepts (i, c)) hi hc budget (fun x => ?_) checks_accepts
    (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Shop) x <;> simp [unitOpenShopSymmetricTransportationDelaysDec, hx]
  · rintro x i hx ⟨hw, σ, hs, hd⟩
    exact ⟨witness x.length i σ, complete hx hw hs hd, short hx hw hs⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
