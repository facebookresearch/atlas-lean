/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Single-machine chains with constant time lags and total completion time belong to NP

The certificate tabulates starts, finishes, and running totals in chain order. It also
supplies each finish plus the lag when there is a successor. All these numbers are at
most the input bound on total completion time. A list of consecutive index pairs lets
the verifier visit every job, including repeated jobs of duration zero, by its position.

At each job the total increases by its completion time. The final total of one chain
is the initial total of the next. We need not test that the first total is zero:
with any nonnegative initial value, the final total bounds the sum. For completeness we
start at zero and use a square table of side one more than the input bit length.
Missing cells read as zero, so soundness does not depend on the shape of the table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

private abbrev Bits := List Bool

/-! ### The certificate and its checks -/

private abbrev Input := SingleMachineChainsTimeLagsTotalCompletionInstance
private abbrev Indices := List (ℕ × ℕ)
private abbrev Cell := ℕ × ℕ × ℕ × ℕ
private abbrev Table := List (List Cell)
private abbrev Cert := Indices × Table

-- The extra column and row store the totals at the ends of chains and of the schedule.
private def cell (t : Table) (c k : ℕ) : Cell := (t.getD c []).getD k (0, 0, 0, 0)
private def start (t : Table) (c k : ℕ) : ℕ := (cell t c k).1
private def finish (t : Table) (c k : ℕ) : ℕ := (cell t c k).2.1
private def ready (t : Table) (c k : ℕ) : ℕ := (cell t c k).2.2.1
private def total (t : Table) (c k : ℕ) : ℕ := (cell t c k).2.2.2

-- Downward closure, together with the explicit length checks below, ensures coverage.
private def Valid (l : Indices) : Prop :=
  ∀ p ∈ l, p.1 + 1 = p.2 ∧ (p.1 = 0 ∨ ∃ q ∈ l, q.2 = p.1)

private def Accept (i : Input) (l : Indices) (t : Table) : Prop :=
  Valid l ∧
  (∃ p ∈ l, i.1.length = p.1 ∧ total t p.1 0 ≤ i.2.2) ∧
  ∀ c ∈ l, c.1 < i.1.length →
    0 < chainLength i c.1 ∧
    (∃ p ∈ l, chainLength i c.1 = p.1 ∧ total t c.1 p.1 = total t c.2 0) ∧
    ∀ k ∈ l, k.1 < chainLength i c.1 →
      start t c.1 k.1 + ptime i c.1 k.1 = finish t c.1 k.1 ∧
      total t c.1 k.1 + finish t c.1 k.1 = total t c.1 k.2 ∧
      (k.2 < chainLength i c.1 →
        finish t c.1 k.1 + i.2.1 = ready t c.1 k.1 ∧ ready t c.1 k.1 ≤ start t c.1 k.2) ∧
      ∀ d ∈ l, d.1 < i.1.length → ∀ j ∈ l, j.1 < chainLength i d.1 →
        (c.1 = d.1 ∧ k.1 = j.1) ∨ finish t c.1 k.1 ≤ start t d.1 j.1 ∨
          finish t d.1 j.1 ≤ start t c.1 k.1

-- A bounded quantifier extends the input by one index pair. Lookups work on
-- arbitrary successful decodings, including noncanonical binary numbers.
private theorem testAccept : Checks fun x : Input × Cert => Accept x.1 x.2.1 x.2.2 := by
  unfold Accept Valid chainLength ptime start finish total ready cell
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | apply Decoded.Test.le
    | exact Reads.self
    | apply Decoded.Readable.add
    | apply Decoded.Readable.len
    | apply Decoded.Readable.get
    | apply Reads.fst
    | apply Reads.snd
    | exact Reads.const 0
    | exact Reads.const 1

/-! ### Soundness -/

private theorem Valid.covers {l : Indices} (h : Valid l) {p : ℕ × ℕ} (hp : p ∈ l)
    {k : ℕ} (hk : k ≤ p.1) : (k, k + 1) ∈ l := by
  induction hk using Nat.decreasingInduction with
  | self => rwa [(h p hp).1, Prod.mk.eta]
  | of_succ j _ ih =>
    obtain hzero | ⟨⟨a, b⟩, hab, hb⟩ := (h _ ih).2
    · exact (Nat.succ_ne_zero j hzero).elim
    have he : a + 1 = b := (h _ hab).1
    change b = j + 1 at hb
    rwa [show j = a by omega, he]

private theorem accumulate (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ k < n, f k + g k = f (k + 1)) :
    f 0 + ∑ k ∈ Finset.range n, g k = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem sound {i : Input} {l : Indices} {t : Table} (h : Accept i l t) :
    WellFormed i ∧ SingleMachineChainsTimeLagsTotalCompletionFeasible i := by
  obtain ⟨hv, ⟨p, hp, hn, hK⟩, hrow⟩ := h
  have hc (c : ℕ) (h : c < i.1.length) : (c, c + 1) ∈ l := hv.covers hp (by omega)
  have hk (c : ℕ) (h : c < i.1.length) (k : ℕ) (h' : k < chainLength i c) :
      (k, k + 1) ∈ l := by
    obtain ⟨q, hq, he, _⟩ := (hrow _ (hc c h) h).2.1
    exact hv.covers hq (h'.le.trans he.le)
  have job (c : ℕ) (h : c < i.1.length) (k : ℕ) (h' : k < chainLength i c) :=
    (hrow _ (hc c h) h).2.2 _ (hk c h k h') h'
  refine ⟨?_, start t, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, h, rfl⟩ := List.getElem_of_mem hr
    have hpos : 0 < chainLength i c := (hrow _ (hc c h) h).1
    rwa [chainLength, List.getD_eq_getElem _ _ h, List.length_pos_iff] at hpos
  · intro c h k h' d hd j hj hne
    rw [(job c h k h').1, (job d hd j hj).1]
    exact ((job c h k h').2.2.2 _ (hc d hd) hd _ (hk d hd j hj) hj).resolve_left
      (fun e => hne (Prod.ext e.1 e.2))
  · intro c h k h'
    have hj := job c h k (by omega)
    obtain ⟨he, hle⟩ := hj.2.2.1 h'
    rw [hj.1, he]
    exact hle
  · rw [← hn] at hK
    have step (c : ℕ) (h : c < i.1.length) : total t c 0 +
        ∑ k ∈ Finset.range (chainLength i c), (start t c k + ptime i c k) = total t (c + 1) 0 := by
      obtain ⟨q, _, he, ht⟩ := (hrow _ (hc c h) h).2.1
      rw [← ht, ← he]
      apply accumulate
      intro k h'
      rw [(job c h k h').1]
      exact (job c h k h').2.1
    have hs := accumulate (fun c => total t c 0) _ _ step
    exact le_trans (Nat.le_add_left _ _) (hs.le.trans hK)

/-! ### Constructing the certificate -/

private def indices (n : ℕ) : Indices := (List.range n).map fun j => (j, j + 1)

private theorem indexMem {j n : ℕ} (h : j < n) : (j, j + 1) ∈ indices n :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr h, rfl⟩

private theorem validIndices (n : ℕ) : Valid (indices n) := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  refine ⟨rfl, ?_⟩
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨_, indexMem (Nat.lt_of_succ_lt (List.mem_range.mp hj)), rfl⟩

-- Clipping keeps unused fields small, including the ready time of the last job of a chain.
private def clip (K : ℕ) (z : Cell) : Cell :=
  (min z.1 K, min z.2.1 K, min z.2.2.1 K, min z.2.2.2 K)

private def matrix (n K : ℕ) (f : ℕ → ℕ → Cell) : Table :=
  (List.range n).map fun c => (List.range n).map fun k => clip K (f c k)

private theorem matrixCell {n c k : ℕ} (hc : c < n) (hk : k < n) (K : ℕ) (f : ℕ → ℕ → Cell) :
    cell (matrix n K f) c k = clip K (f c k) := by
  unfold cell matrix
  rw [List.getD_eq_getElem _ [] (by simpa using hc), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

private theorem complete {i : Input} {n : ℕ} (hn : i.1.length < n)
    (hlen : ∀ c < i.1.length, chainLength i c < n) (hw : WellFormed i)
    (hf : SingleMachineChainsTimeLagsTotalCompletionFeasible i) :
    ∃ f, Accept i (indices n) (matrix n i.2.2 f) := by
  obtain ⟨S, hno, hlag, hbound⟩ := hf
  let C := fun c k => S c k + ptime i c k
  let part := fun c k => ∑ j ∈ Finset.range k, C c j
  let prev := fun c => ∑ d ∈ Finset.range c, part d (chainLength i d)
  let f := fun c k => (S c k, C c k, C c k + i.2.1, prev c + part c k)
  let t := matrix n i.2.2 f
  have bound : prev i.1.length ≤ i.2.2 := hbound
  have prev_le (c : ℕ) (hc : c ≤ i.1.length) : prev c ≤ i.2.2 :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hc)).trans bound
  have next (c : ℕ) : prev (c + 1) = prev c + part c (chainLength i c) :=
    Finset.sum_range_succ _ _
  have part_le (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k ≤ chainLength i c) :
      prev c + part c k ≤ i.2.2 := by
    have h := prev_le (c + 1) hc
    rw [next] at h
    exact (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) _).trans h
  have finish_le (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k < chainLength i c) :
      C c k ≤ i.2.2 := by
    have h := part_le c hc (k + 1) hk
    unfold part at h
    rw [Finset.sum_range_succ] at h
    omega
  have start_le (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k < chainLength i c) :
      S c k ≤ i.2.2 := (Nat.le_add_right _ _).trans (finish_le c hc k hk)
  have hs (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k < chainLength i c) :
      start t c k = S c k := by
    unfold start t
    rw [matrixCell (hc.trans hn) (hk.trans (hlen c hc))]
    exact min_eq_left (start_le c hc k hk)
  have he (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k < chainLength i c) :
      finish t c k = C c k := by
    unfold finish t
    rw [matrixCell (hc.trans hn) (hk.trans (hlen c hc))]
    exact min_eq_left (finish_le c hc k hk)
  have ht (c : ℕ) (hc : c < i.1.length) (k : ℕ) (hk : k ≤ chainLength i c) :
      total t c k = prev c + part c k := by
    unfold total t
    rw [matrixCell (hc.trans hn) (hk.trans_lt (hlen c hc))]
    exact min_eq_left (part_le c hc k hk)
  have hz (c : ℕ) (hc : c ≤ i.1.length) : total t c 0 = prev c := by
    unfold total t
    rw [matrixCell (hc.trans_lt hn) (by omega)]
    change min (prev c + part c 0) i.2.2 = _
    simpa [part] using min_eq_left (prev_le c hc)
  refine ⟨f, validIndices n, ⟨_, indexMem hn, rfl, ?_⟩, ?_⟩
  · exact (hz _ le_rfl).le.trans bound
  intro p hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  intro hc
  refine ⟨?_, ⟨_, indexMem (hlen c hc), rfl, ?_⟩, ?_⟩
  · change 0 < (i.1.getD c []).length
    rw [List.getD_eq_getElem _ _ hc, List.length_pos_iff]
    exact hw _ (List.getElem_mem hc)
  · exact (ht c hc _ le_rfl).trans ((next c).symm.trans (hz _ hc).symm)
  intro q hq
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  intro hk
  change c < i.1.length at hc
  change k < chainLength i c at hk
  dsimp only
  rw [hs c hc k hk, he c hc k hk, ht c hc k hk.le, ht c hc (k + 1) hk]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [part, Finset.sum_range_succ, add_assoc]
  · intro hnext
    have hl : C c k + i.2.1 ≤ S c (k + 1) := hlag c hc k hnext
    have hr : ready t c k = C c k + i.2.1 := by
      unfold ready t
      rw [matrixCell (hc.trans hn) (hk.trans (hlen c hc))]
      exact min_eq_left (hl.trans (start_le c hc _ hnext))
    rw [hr, hs c hc _ hnext]
    exact ⟨rfl, hl⟩
  · intro d _ hd j _ hj
    rw [hs d.1 hd j.1 hj, he d.1 hd j.1 hj]
    by_cases h : (c, k) = (d.1, j.1)
    · exact Or.inl (Prod.mk.inj h)
    · exact Or.inr (hno c hc k hk _ hd _ hj h)

/-! ### A cubic bound on the encoded certificate -/

private theorem inputBounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.length < x.length + 1 ∧ (∀ c < i.1.length, chainLength i c < x.length + 1) ∧
      i.2.2.size ≤ x.length + 1 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  have hn := decoded_list_length_le ha
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) ha
  have hK := NatPair.decoded_payload_length_le hb
  simp only [BinaryNatEncoding.length_encodeNat] at hK
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_, ((Nat.le_add_left _ _).trans hK).trans (by omega)⟩
  intro c hc
  unfold chainLength
  rw [List.getD_eq_getElem _ _ hc]
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem hc))
  omega

private theorem short {n K : ℕ} (hn : 1 ≤ n) (hK : K.size ≤ n) (f : ℕ → ℕ → Cell) :
    (bitEncode (indices n, matrix n K f)).length ≤ 62 * n ^ 3 := by
  have hi : (bitEncode (indices n)).length ≤ n * (2 * (3 * n + 1) + 1) := by
    have h := length_bitEncode_list_le (l := indices n) (m := 3 * n + 1) (by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      have h1 : (j + 1).size ≤ n := Nat.size_le.mpr
        (lt_of_le_of_lt (List.mem_range.mp hj) Nat.lt_two_pow_self)
      have h0 := (Nat.size_le_size (Nat.le_succ j)).trans h1
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only
      omega)
    simpa [indices] using h
  have hm : (bitEncode (matrix n K f)).length ≤ n * (2 * (n * (2 * (7 * n + 3) + 1)) + 1) := by
    have h := length_bitEncode_list_le (l := matrix n K f) (m := n * (2 * (7 * n + 3) + 1)) (by
      intro r hr
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
      apply le_trans (length_bitEncode_list_le (m := 7 * n + 3) ?_) (by simp)
      intro z hz
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
      have small (a : ℕ) : (min a K).size ≤ n := (Nat.size_le_size (min_le_right a K)).trans hK
      simp only [clip, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := small (f c k).1
      have := small (f c k).2.1
      have := small (f c k).2.2.1
      have := small (f c k).2.2.2
      omega)
    simpa [matrix] using h
  rw [length_bitEncode_prod]
  have h1 : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
  have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
  nlinarith only [hi, hm, h1, h2, hn]

/-- **SINGLE-MACHINE CHAINS WITH CONSTANT TIME LAGS AND TOTAL COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem singleMachineChainsTimeLagsTotalCompletion_mem_NP :
    singleMachineChainsTimeLagsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat)) pair
  have ht : PolyDecodable Table := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pair)))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list pair) ht
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ SingleMachineChainsTimeLagsTotalCompletionFeasible i)
    (check := fun i z => Accept i z.1 z.2) hi hc (Polynomial.C 62 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) testAccept (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [singleMachineChainsTimeLagsTotalCompletionDec, hx]
  · obtain ⟨hn, hl, hK⟩ := inputBounds hx
    obtain ⟨f, ha⟩ := complete hn hl hg.1 hg.2
    exact ⟨(indices (x.length + 1), matrix (x.length + 1) i.2.2 f), ha,
      by simpa using short (by omega) hK f⟩

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
