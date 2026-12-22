/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Unit open shop with symmetric transportation delays belongs to NP

The certificate gives start times and a list of numbers. The list supplies both the indices
for the verifier's loops and witnesses to binary additions. Checking that zero occurs and that
successors occur up to both dimensions prevents omitted checks. The verifier never loops up to
a binary input number: it scans just the supplied lists, even on malformed inputs.

`Reads` and `Checks` track polynomial-time operations on raw frames along with their meaning
on successfully decoded inputs. Thus nested scans can refer to the instance and previously
bound indices without assuming the frames use canonical representations of numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)
open NoWaitFlowShopScheduling (taskLength)

section Scans

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ r : List Bool → Bool, IsPolyTime r ∧
    ∀ s a, bitDecode s = some a → (r s = true ↔ P a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.num (n : ℕ) : Reads (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (he s a ha)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (he s a ha)).2⟩

private theorem Reads.getD {l : A → List B} {j : A → ℕ} (hl : Reads l) (hj : Reads j) (d : B) :
    Reads (fun a => (l a).getD (j a) d) := by
  obtain ⟨xs, hx, hxs⟩ := hl
  obtain ⟨k, hk, he⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hx) (polyFrameAt hk hx) (polyConst (bitEncode d)), ?_⟩
  intro s a ha
  have h : decodeNat (k s) = j a := Option.some.inj (he s a ha)
  dsimp only
  rw [frameLt_decode (hxs s a ha), ← h]
  by_cases hlt : decodeNat (k s) < (l a).length
  · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
    exact frameAt_decode (hxs s a ha) hlt
  · simp [hlt, bitDecode_bitEncode]

variable {P Q : A → Prop} {f g t : A → ℕ} {l : A → List B}

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, h, hh⟩ := hp
  obtain ⟨_, k, hk⟩ := hq
  refine ⟨_, combine Bool.and h k, fun s a ha => ?_⟩
  rw [Bool.and_eq_true, hh s a ha, hk s a ha]

private theorem Checks.neg (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨_, h, hh⟩ := hp
  refine ⟨_, polyNotB h, fun s a ha => ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (hh s a ha)

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a → Q a) := by
  classical
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem Checks.all {R : A → B → Prop} (hl : Reads l)
    (hr : Checks (fun p : A × B => R p.1 p.2)) : Checks (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨x, hx, he⟩ := hl
  obtain ⟨r, h, hh⟩ := hr
  refine ⟨_, polyAllF (P := fun c b => r (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp h) (c := id)
    ⟨Turing.idComputableInPolyTime bitEncode⟩ hx, ?_⟩
  intro s a ha
  rw [allF_decode (Q := fun b => decide (R a b)) (he s a ha)]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro u b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    apply hh _ (a, b)
    simp [bitDecode_prod_eq, undelimit_delimit, ha, hb]

private theorem Checks.some {R : A → B → Prop} (hl : Reads l)
    (hr : Checks (fun p : A × B => R p.1 p.2)) : Checks (fun a => ∃ b ∈ l a, R a b) := by
  classical
  simpa using (Checks.all (R := fun a b => ¬ R a b) hl hr.neg).neg

private theorem Checks.eq (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) := by
  obtain ⟨_, h, hh⟩ := hf
  obtain ⟨_, k, hk⟩ := hg
  refine ⟨_, polyNatEq h k, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hh s a ha), Option.some.inj (hk s a ha)]

private theorem Checks.lt (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) := by
  obtain ⟨_, h, hh⟩ := hf
  obtain ⟨_, k, hk⟩ := hg
  refine ⟨_, polyNatLt h k, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hh s a ha), Option.some.inj (hk s a ha)]

private theorem Checks.add (hf : Reads f) (hg : Reads g) (ht : Reads t) :
    Checks (fun a => f a + g a = t a) := by
  obtain ⟨_, h, hh⟩ := hf
  obtain ⟨_, k, hk⟩ := hg
  obtain ⟨_, u, hu⟩ := ht
  refine ⟨_, polyNatAdd h k u, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hh s a ha), Option.some.inj (hk s a ha),
    Option.some.inj (hu s a ha)]

private theorem Checks.index (hf : Reads f) (hl : Reads l) :
    Checks (fun a => f a < (l a).length) := by
  obtain ⟨_, h, hh⟩ := hf
  obtain ⟨_, k, hk⟩ := hl
  refine ⟨_, polyFrameLt h k, fun s a ha => ?_⟩
  rw [frameLt_decode (hk s a ha), decide_eq_true_eq, Option.some.inj (hh s a ha)]

private theorem Checks.length (hl : Reads l) (hf : Reads f) :
    Checks (fun a => (l a).length = f a) := by
  obtain ⟨_, h, hh⟩ := hf
  obtain ⟨_, k, hk⟩ := hl
  refine ⟨_, polyFrameCountEq h k, fun s a ha => ?_⟩
  rw [frameCountEq_decode (hk s a ha), decide_eq_true_eq, Option.some.inj (hh s a ha)]

end Scans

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

private theorem checks_accepts : Checks accepts := by
  unfold accepts shape NoWaitFlowShopScheduling.WellFormed covers matrix times cell Ne
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.some
    | apply Checks.neg
    | apply Checks.imp
    | apply Checks.length
    | apply Checks.index
    | apply Checks.add
    | apply Checks.eq
    | apply Checks.lt
    | apply Reads.getD
    | apply Reads.input
    | apply Reads.left
    | apply Reads.right
    | apply Reads.num

-- Check decodability before relying on the meaning of the raw scans.
private theorem verifier :
    ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧ ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts (i, c) := by
  obtain ⟨r, hr, he⟩ := checks_accepts
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have rows := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hd : PolyDecodable (Shop × Certificate) :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod rows polyDecodable_nat)) rows)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) rows)
  refine ⟨fun q => (bitDecode (α := Shop × Certificate) (delimit q.1 ++ q.2)).isSome &&
    r (delimit q.1 ++ q.2), ?_, ?_⟩
  · refine polyFromRaw (combine Bool.and (hd _ hp) (hp.comp hr)) ?_
    rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    simp only [bitDecode_prod_eq (α := Shop) (β := Certificate), undelimit_delimit,
      Option.bind_some]
    cases hi : bitDecode (α := Shop) x with
    | none => simp
    | some i =>
      cases hc : bitDecode (α := Certificate) w with
      | none => simp
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by
          rw [bitDecode_prod_eq, undelimit_delimit]
          simp [hi, hc]
        simp [he _ _ h]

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
    · exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (List.mem_range.mp ha).le
    · simp only [sums, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and] at ha
      obtain ⟨j, p, q, rfl⟩ := ha
      exact (Nat.size_le_size (min_le_right _ _)).trans hD
  have hrows : (bitEncode s).length ≤ n * (2 * (n * (2 * (n + 1) + 1)) + 1) := by
    refine (length_encode_list_le (n * (2 * (n + 1) + 1)) s ?_).trans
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
  obtain ⟨R, hR, he⟩ := verifier
  refine ⟨budget, R, hR, fun x => ?_⟩
  constructor
  · intro h
    unfold unitOpenShopSymmetricTransportationDelaysDec at h
    cases hx : bitDecode (α := Shop) x with
    | none => rw [hx] at h; contradiction
    | some i =>
      rw [hx, decide_eq_true_eq] at h
      obtain ⟨hw, σ, hs, hd⟩ := h
      exact ⟨bitEncode (witness x.length i σ), short hx hw hs,
        (he _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hx hw hs hd⟩⟩
  · rintro ⟨w, _, h⟩
    obtain ⟨i, c, hx, _, ha⟩ := (he _ _).mp h
    unfold unitOpenShopSymmetricTransportationDelaysDec
    rw [hx, decide_eq_true_eq]
    exact sound ha

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
