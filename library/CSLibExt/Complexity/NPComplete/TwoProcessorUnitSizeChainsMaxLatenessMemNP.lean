/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.Nodup

/-!
# Two-processor unit tasks with sizes, chains and maximum lateness belong to NP

The certificate lists indices, start times and the two sides of the strict inequality
`start + due⁻ + K⁻ < due⁺ + K⁺`. The verifier checks both sums on the decoded fields. It checks
capacity by comparing pairs and triples of tasks and rules out cycles by strict increase of
the start times. The index list contains both input list lengths and is closed under taking
predecessors. Thus the verifier can inspect all positions, including distinct occurrences of
identical arcs, by looping only over explicit frames. Missing certificate entries read as zero;
this still gives a total schedule on the tasks. For completeness we supply all entries: each
start and each sum is at most `due⁺ + K⁺`, so the certificate fits in `24 (|x| + 2)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)

private abbrev Bits := List Bool

/-! ### Certificate conditions -/

private abbrev Input := TwoProcessorUnitSizeChainsMaxLatenessInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Data := Input × Cert

private def indices (i : Input) (w : Cert) : Prop :=
  (∃ j ∈ w.1, i.1.length = j) ∧ (∃ j ∈ w.1, i.2.1.length = j) ∧
    ∀ j ∈ w.1, j = 0 ∨ ∃ k ∈ w.1, k + 1 = j

private def start (w : Cert) (j : ℕ) := w.2.1.getD j 0

private def dates (i : Input) (w : Cert) : Prop :=
  0 < i.1.length ∧ ∀ j ∈ w.1, j < i.1.length →
    let t := i.1.getD j (0, 0, 0)
    let p := w.2.2.1.getD j 0
    let q := w.2.2.2.getD j 0
    (t.1 = 1 ∨ t.1 = 2) ∧ start w j + t.2.2 + i.2.2.2 = p ∧ t.2.1 + i.2.2.1 = q ∧ p < q

private def slots (i : Input) (w : Cert) : Prop :=
  ∀ j ∈ w.1, j < i.1.length → ∀ k ∈ w.1, k < i.1.length → start w j = start w k →
    j = k ∨ ((i.1.getD j (0, 0, 0)).1 = 1 ∧
      ∀ l ∈ w.1, l < i.1.length → start w j = start w l → j = l ∨ k = l)

private def arcs (i : Input) (w : Cert) : Prop :=
  ∀ j ∈ w.1, j < i.2.1.length →
    let a := i.2.1.getD j (0, 0)
    a.1 < i.1.length ∧ a.2 < i.1.length ∧ start w a.1 < start w a.2 ∧
      ∀ k ∈ w.1, k < i.2.1.length →
        let b := i.2.1.getD k (0, 0)
        (a.1 = b.1 ∨ a.2 = b.2) → j = k

private def accepts (p : Data) : Prop :=
  indices p.1 p.2 ∧ dates p.1 p.2 ∧ slots p.1 p.2 ∧ arcs p.1 p.2

private theorem checksAccepts : Checks accepts := by
  unfold accepts indices dates slots arcs start
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Reads.const
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Readable.get
    | apply Decoded.Readable.len
    | apply Decoded.Readable.add

/-! ### Recovering the scheduling constraints -/

private theorem covers {l : List ℕ} (h : ∀ j ∈ l, j = 0 ∨ ∃ k ∈ l, k + 1 = j)
    {n : ℕ} (hn : ∃ j ∈ l, n = j) : ∀ j : Fin n, j.val ∈ l := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    obtain ⟨j, hj, heq⟩ := hn
    rw [← heq] at hj
    obtain ⟨k, hk, he⟩ := (h _ hj).resolve_left (Nat.succ_ne_zero _)
    have : k = n := by omega
    subst k
    intro a
    by_cases ha : a.val = n
    · rwa [ha]
    · exact ih ⟨n, hk, rfl⟩ ⟨a.val, by omega⟩

private theorem over {l : List ℕ} {n : ℕ} (h : ∀ j : Fin n, j.val ∈ l) (P : ℕ → Prop) :
    (∀ j ∈ l, j < n → P j) ↔ ∀ j : Fin n, P j.val :=
  ⟨fun f j => f _ (h j) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

-- A slot either holds at most one task, or exactly two tasks of size one.
private theorem capacity {n : ℕ} (s z : Fin n → ℕ) (hz : ∀ j, z j = 1 ∨ z j = 2) :
    (∀ j k, s j = s k → j = k ∨ (z j = 1 ∧ ∀ l, s j = s l → j = l ∨ k = l)) ↔
    ∀ u, (∑ j ∈ Finset.univ.filter fun j => s j = u, z j) ≤ 2 := by
  constructor
  · intro h u
    let t := Finset.univ.filter fun j => s j = u
    have same {a b} (ha : a ∈ t) (hb : b ∈ t) : s a = s b :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    have ht : t.card ≤ 2 := by
      by_contra! hc
      obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.mp hc
      exact (((h a b (same ha hb)).resolve_left ab).2 c (same ha hc)).elim ac bc
    by_cases he : t.card = 2
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp he
      have hs := same (a := a) (b := b) (by simp [he]) (by simp [he])
      change t.sum z ≤ 2
      rw [he, Finset.sum_pair hab, ((h a b hs).resolve_left hab).1,
        ((h b a hs.symm).resolve_left hab.symm).1]
    · refine (t.sum_le_card_nsmul z 2 (fun j _ => by have := hz j; omega)).trans ?_
      simp only [smul_eq_mul]
      omega
  · intro h a b hs
    by_cases hab : a = b
    · exact Or.inl hab
    let t := Finset.univ.filter fun j => s j = s a
    have sub : ({a, b} : Finset (Fin n)) ⊆ t := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h'
      · simp [t]
      · simp [t, Finset.mem_singleton.mp h', hs]
    have hp := (Finset.sum_le_sum_of_subset (f := z) sub).trans (h (s a))
    rw [Finset.sum_pair hab] at hp
    refine Or.inr ⟨by have := hz a; have := hz b; omega, fun c hc => ?_⟩
    have ht : t.card ≤ 2 := calc
      _ = ∑ _j ∈ t, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ t, z j := Finset.sum_le_sum fun j _ => by have := hz j; omega
      _ ≤ 2 := h (s a)
    by_contra! hne
    exact (not_lt.mpr ht) (Finset.two_lt_card_iff.mpr
      ⟨a, b, c, sub (by simp), sub (by simp), by simp [t, hc], hab, hne.1, hne.2⟩)

private theorem arcs_iff {i : Input} {w : Cert} (hi : indices i w) :
    arcs i w ↔ ChainsWellFormed i.1.length i.2.1 ∧
      ∀ a b : Fin i.1.length, (a.val, b.val) ∈ i.2.1 → start w a.val + 1 ≤ start w b.val := by
  have ha := covers hi.2.2 hi.2.1
  simp only [arcs, over ha, List.getD_eq_get, Fin.val_inj]
  constructor
  · intro h
    have step : ∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2 < i.1.length ∧ start w a.1 < start w a.2 := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨(h j).1, (h j).2.1, (h j).2.2.1⟩
    have uniq : ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.1 = b.1 ∨ a.2 = b.2 → a = b := by
      intro a ha b hb he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ ((h j).2.2.2 k he)
    refine ⟨⟨List.nodup_iff_injective_get.mpr (fun j k he =>
      (h j).2.2.2 k (Or.inl (congrArg Prod.fst he))), fun a ha =>
      ⟨(step a ha).1, (step a ha).2.1⟩, fun a ha b hb he => uniq a ha b hb (.inl he),
      fun a ha b hb he => uniq a ha b hb (.inr he), ?_⟩, fun _ _ he => (step _ he).2.2⟩
    have inc : ∀ {a b}, Relation.TransGen (fun u v => (u, v) ∈ i.2.1) a b →
        start w a < start w b := by
      intro a b hab
      induction hab with
      | single he => exact (step _ he).2.2
      | tail _ he ih => exact ih.trans (step _ he).2.2
    exact fun _ hc => lt_irrefl _ (inc hc)
  · rintro ⟨⟨hnd, hb, hf, hg, -⟩, hs⟩ j
    have hj := i.2.1.get_mem j
    obtain ⟨h₁, h₂⟩ := hb _ hj
    refine ⟨h₁, h₂, hs ⟨_, h₁⟩ ⟨_, h₂⟩ hj, fun k he => List.nodup_iff_injective_get.mp hnd ?_⟩
    exact he.elim (hf _ hj _ (i.2.1.get_mem k)) (hg _ hj _ (i.2.1.get_mem k))

private theorem slots_iff {i : Input} {w : Cert} (hi : indices i w)
    (hz : ∀ j, (i.1.get j).1 = 1 ∨ (i.1.get j).1 = 2) :
    slots i w ↔ ∀ u, (∑ j ∈ Finset.univ.filter fun j : Fin i.1.length => start w j.val = u,
      (i.1.get j).1) ≤ 2 := by
  simp only [slots, over (covers hi.2.2 hi.1), List.getD_eq_get, Fin.val_inj]
  exact capacity (fun j => start w j.val) _ hz

private theorem sound {i : Input} {w : Cert} (h : accepts (i, w)) :
    WellFormed i ∧ TwoProcessorUnitSizeChainsMaxLatenessFeasible i := by
  change indices i w ∧ dates i w ∧ slots i w ∧ arcs i w at h
  obtain ⟨hi, hd, hs, ha⟩ := h
  simp only [dates, over (covers hi.2.2 hi.1), List.getD_eq_get] at hd
  obtain ⟨hw, hp⟩ := (arcs_iff hi).mp ha
  refine ⟨⟨List.length_pos_iff.mp hd.1, ?_, hw⟩, fun j => start w j.val,
    (slots_iff hi (fun j => (hd.2 j).1)).mp hs, hp, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (hd.2 j).1
  · intro j
    obtain ⟨-, he, hf, hl⟩ := hd.2 j
    dsimp only [intOf]
    omega

/-! ### Short witnesses -/

private def lhs (i : Input) (s : Fin i.1.length → ℕ) (j : Fin i.1.length) :=
  s j + (i.1.get j).2.2 + i.2.2.2

private def rhs (i : Input) (j : Fin i.1.length) := (i.1.get j).2.1 + i.2.2.1

private def witness (i : Input) (s : Fin i.1.length → ℕ) : Cert :=
  (List.range (max i.1.length i.2.1.length + 1), List.ofFn s, List.ofFn (lhs i s),
    List.ofFn (rhs i))

private theorem getFn {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {i : Input} (hw : WellFormed i) {s : Fin i.1.length → ℕ}
    (hs : ∀ u, (∑ j ∈ Finset.univ.filter fun j => s j = u, (i.1.get j).1) ≤ 2)
    (hp : ∀ a b : Fin i.1.length, (a.val, b.val) ∈ i.2.1 → s a + 1 ≤ s b)
    (hl : ∀ j, lhs i s j < rhs i j) : accepts (i, witness i s) := by
  have hi : indices i (witness i s) := by
    simp only [indices, witness, List.mem_range]
    refine ⟨⟨_, by omega, rfl⟩, ⟨_, by omega, rfl⟩, ?_⟩
    rintro (_ | j) hj
    · exact .inl rfl
    · exact .inr ⟨j, by omega, rfl⟩
  have hz := fun j => hw.2.1 _ (i.1.get_mem j)
  refine ⟨hi, ?_, (slots_iff hi hz).mpr ?_, (arcs_iff hi).mpr ⟨hw.2.2, ?_⟩⟩
  · change dates i (witness i s)
    rw [dates, over (covers hi.2.2 hi.1)]
    refine ⟨List.length_pos_iff.mpr hw.1, fun j => ?_⟩
    simp only [List.getD_eq_get, start, witness, getFn]
    exact ⟨hz j, rfl, rfl, hl j⟩
  · simpa only [start, witness, getFn] using hs
  · simpa only [start, witness, getFn] using hp

-- The positive parts of the due date and bound each need at most |x| + 1 bits.
private theorem rhs_size {x : Bits} {i : Input} (hx : bitDecode x = some i) (j : Fin i.1.length) :
    (rhs i j).size ≤ x.length + 2 := by
  obtain ⟨t, r, rfl, ht, hr⟩ := decoded_pair_parts hx
  obtain ⟨a, b, rfl, _, hb⟩ := decoded_pair_parts hr
  have hk := NatPair.decoded_payload_length_le hb
  let f := fun p : ℕ × ℕ × ℕ => p.2.1.size
  have hf : ∀ y p, bitDecode y = some p → f p ≤ y.length := by
    rintro y ⟨z, d, e⟩ hy
    obtain ⟨u, v, rfl, _, hv⟩ := decoded_pair_parts hy
    have := NatPair.decoded_payload_length_le hv
    simp only [BinaryNatEncoding.length_encodeNat, List.length_append, length_delimit, f] at *
    omega
  have hd := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) (i.1.get_mem j))).trans
    (sum_le_of_decode f hf ht)
  simp only [BinaryNatEncoding.length_encodeNat] at hk
  refine (size_add_le _ _).trans (Nat.succ_le_succ (max_le ?_ ?_))
  · apply hd.trans
    simp only [List.length_append, length_delimit]
    omega
  · apply ((Nat.le_add_right _ _).trans hk).trans
    simp only [List.length_append, length_delimit]
    omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {s : Fin i.1.length → ℕ} (hl : ∀ j, lhs i s j < rhs i j) :
    (bitEncode (witness i s)).length ≤ 24 * (x.length + 2) ^ 2 := by
  let m := x.length + 2
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have ha : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have bound (f : Fin i.1.length → ℕ) (h : ∀ j, f j ≤ rhs i j) :
      (bitEncode (List.ofFn f)).length ≤ m * (2 * m + 1) := by
    refine (list_nat_encode_length_le _ m ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact (Nat.size_le_size (h j)).trans (rhs_size hx j)
    · rw [List.length_ofFn]; omega
  have h₁ := bound s fun j => by have := hl j; unfold lhs at this; omega
  have h₂ := bound (lhs i s) fun j => (hl j).le
  have h₃ := bound (rhs i) fun _ => le_rfl
  have h₀ := bounded_nat_list_encode_length_le (List.range (max i.1.length i.2.1.length + 1)) m
    (by rw [List.length_range]; omega) (fun _ hj => by have := List.mem_range.mp hj; omega)
  change _ ≤ 24 * m ^ 2
  simp only [witness, length_bitEncode_prod]
  have hm : 1 ≤ m := by omega
  nlinarith

/-- **MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitSizeChainsMaxLateness_mem_NP :
    twoProcessorUnitSizeChainsMaxLatenessDec ∈ Cslib.Complexity.NP := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
    (polyDecodable_prod (polyDecodable_list pair) pair)
  have ns := polyDecodable_list polyDecodable_nat
  have cert : PolyDecodable Cert :=
    polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_prod ns ns))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
    TwoProcessorUnitSizeChainsMaxLatenessFeasible i) (check := fun i w => accepts (i, w))
    inst cert (Polynomial.C 24 * (Polynomial.X + Polynomial.C 2) ^ 2) (fun x => ?_)
    checksAccepts (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Input) x <;> simp [twoProcessorUnitSizeChainsMaxLatenessDec, hx]
  · rintro x i hx ⟨hw, s, hs, hp, hd⟩
    have hl : ∀ j, lhs i s j < rhs i j := by
      intro j
      have := hd j
      unfold intOf at this
      unfold lhs rhs
      omega
    exact ⟨witness i s, complete hw hs hp hl, by simpa using short hx hl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
